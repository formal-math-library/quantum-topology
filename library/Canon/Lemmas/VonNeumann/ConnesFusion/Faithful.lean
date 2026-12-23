import Canon.Lemmas.VonNeumann.ConnesFusion.BoundedVectors
import Canon.Lemmas.VonNeumann.ConnesFusion.Functoriality
import Canon.Lemmas.VonNeumann.NormalHom.Range
import Canon.Lemmas.VonNeumann.NormalHom.Kernel

/-!
# Faithfulness of Connes fusion

Fusion with a bimodule whose relevant action is injective is a faithful functor: a map of one
factor is determined by the map it induces on the fusion.

## Main results

* `VonNeumannAlgebra.StandardForm.eq_zero_of_forall_innerN_apply`: the inner products of the
  bounded vectors of a bimodule with injective right action act nondegenerately in every normal
  representation.
* `VonNeumannAlgebra.RelativeTensorProduct.mapFirst_injective`,
  `VonNeumannAlgebra.RelativeTensorProduct.mapSecond_injective`: faithfulness in either variable.
-/

universe u

open CategoryTheory
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

variable {H H' K L L' G : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {M : VonNeumannAlgebra H} {M' : VonNeumannAlgebra H'} {N : VonNeumannAlgebra K}
  {P : VonNeumannAlgebra L} {P' : VonNeumannAlgebra L'}
  {S : StandardForm N} {X : Bimodule M N}

namespace StandardForm

omit [CompleteSpace G] in
/-- An operator that vanishes after every bounded vector is zero. -/
theorem eq_zero_of_forall_comp_eq_zero {A : X.space →L[ℂ] G}
    (h : ∀ ξ : S.boundedVectors X, A ∘L ξ.1 = 0) : A = 0 := by
  have hle : S.boundedRange X ≤ LinearMap.ker A.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) A.isClosed_ker
    rintro _ ⟨ξ, v, rfl⟩
    exact congrArg (fun T : S.space →L[ℂ] G => T v) (h ξ)
  rw [S.topologicalClosure_boundedRange_eq_top X] at hle
  exact ContinuousLinearMap.ext fun v => hle (Submodule.mem_top (x := v))

/-- Precomposition with the left action of the standard form preserves bounded vectors. -/
theorem comp_rep_mem_boundedVectors (ξ : S.boundedVectors X) (n : N.toStarSubalgebra) :
    ξ.1 ∘L S.rep n ∈ S.boundedVectors X := mem_boundedVectors.2 fun y => by
  have h : S.rep n ∘L (S.right y).unop = (S.right y).unop ∘L S.rep n :=
    S.toBimodule.left_right_comm n y
  rw [ContinuousLinearMap.comp_assoc, h, ← ContinuousLinearMap.comp_assoc,
    mem_boundedVectors.1 ξ.2 y, ContinuousLinearMap.comp_assoc]

/-- A central element that annihilates every bounded vector from the right acts as zero. -/
theorem right_eq_zero_of_forall_comp_rep_eq_zero
    {c : N.toStarSubalgebra} (hc : ∀ y, Commute y c)
    (h : ∀ ξ : S.boundedVectors X, ξ.1 ∘L S.rep c = 0) : (X.right c).unop = 0 := by
  have hcN : (c : K →L[ℂ] K) ∈ N.commutant :=
    mem_commutant_iff.2 fun y hy => congrArg Subtype.val (hc ⟨y, hy⟩).eq
  exact eq_zero_of_forall_comp_eq_zero (S := S) fun ξ => by
    rw [← mem_boundedVectors.1 ξ.2 c, S.right_of_mem_center c hcN, h]

/-- If every central element of `N` that acts as zero from the right on `X` kills `q`, the inner
products of bounded vectors act nondegenerately on what `q` fixes in a normal representation. -/
theorem eq_zero_of_forall_innerN_apply_of_fixed {q : N.toStarSubalgebra}
    (hq : ∀ c, (∀ y, Commute y c) → (X.right c).unop = 0 → c * q = 0)
    (π : N.toStarSubalgebra →⋆ₐ[ℂ] (G →L[ℂ] G)) (hπ : IsNormalMap fun n => π n) {u : G}
    (hu : π q u = u) (h : ∀ ξ ξ' : S.boundedVectors X, π (innerN ξ ξ') u = 0) : u = 0 := by
  let U : Submodule ℂ G :=
    ⨅ (ξ : S.boundedVectors X) (ξ' : S.boundedVectors X),
      LinearMap.ker (π (innerN ξ ξ')).toLinearMap
  have hU : ∀ v, v ∈ U ↔ ∀ ξ ξ' : S.boundedVectors X, π (innerN ξ ξ') v = 0 := fun v => by
    simp [U, Submodule.mem_iInf]
  have hclosed : IsClosed (U : Set G) := by
    simp only [U, Submodule.coe_iInf]
    exact isClosed_iInter fun ξ => isClosed_iInter fun ξ' => (π (innerN ξ ξ')).isClosed_ker
  have : CompleteSpace U := hclosed.completeSpace_coe
  -- the subspace is invariant
  have hinv : ∀ n, ∀ v ∈ U, π n v ∈ U := fun n v hv => (hU _).2 fun ξ ξ' => by
    have hmul : innerN ξ ⟨ξ'.1 ∘L S.rep n, comp_rep_mem_boundedVectors ξ' n⟩ =
        innerN ξ ξ' * n := S.rep_injective <| by
      rw [map_mul, rep_innerN, rep_innerN, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_assoc]
    have := (hU v).1 hv ξ ⟨ξ'.1 ∘L S.rep n, comp_rep_mem_boundedVectors ξ' n⟩
    rwa [hmul, map_mul, mul_apply_eq_comp] at this
  have he : U.starProjection ∈ (IsNormalMap.range π hπ).commutant := by
    rw [mem_commutant_iff]
    rintro y ⟨n, rfl⟩
    have key : ∀ m, π m * U.starProjection = U.starProjection * π m * U.starProjection :=
      fun m => ContinuousLinearMap.ext fun v => (Submodule.starProjection_eq_self_iff.2
        (hinv m _ (U.starProjection_apply_mem v))).symm
    have h2 := congrArg star (key (star n))
    rw [star_mul, star_mul, star_mul, (isSelfAdjoint_starProjection U).star_eq, map_star,
      star_star] at h2
    exact ((key n).trans ((mul_assoc _ _ _).trans h2.symm))
  let f := (reduceRep U he).comp (IsNormalMap.toRange π hπ).toStarAlgHom
  have hf : IsNormalMap fun n => f n :=
    (isNormalMap_reduceRep U he).comp (IsNormalMap.toRange π hπ)
  obtain ⟨z, hzp, hzc, hz1, hker, -⟩ := IsNormalMap.exists_central_projection_ker f hf
  have hz0 : z * q = 0 := hq z hzc <| right_eq_zero_of_forall_comp_rep_eq_zero (S := S) hzc
    fun ξ => by
    have h0 : innerN ξ ξ * z = 0 := (hker _).1 <| by
      ext v
      rw [StarAlgHom.comp_apply, coe_reduceRep_apply]
      exact (hU _).1 v.2 ξ ξ
    refine norm_eq_zero.1 (mul_self_eq_zero.1 ?_)
    rw [← ContinuousLinearMap.norm_adjoint_comp_self, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint (S.rep z), ← map_star, hzp.isSelfAdjoint.star_eq,
      ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (ContinuousLinearMap.adjoint ξ.1), ← rep_innerN,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← map_mul, h0, map_zero,
      mul_zero, norm_zero]
  have hzu : π z u = u := by
    have e : f z ⟨u, (hU u).2 h⟩ = ⟨u, (hU u).2 h⟩ := by rw [hz1]; rfl
    have e' := congrArg Subtype.val e
    rwa [StarAlgHom.comp_apply, coe_reduceRep_apply] at e'
  rw [← hzu, ← hu, ← mul_apply_eq_comp, ← map_mul, hz0, map_zero, zero_apply]

/-- If the right action of `X` is injective, the inner products of its bounded vectors act
nondegenerately in every normal representation of `N`. -/
theorem eq_zero_of_forall_innerN_apply (hX : Function.Injective X.right)
    (π : N.toStarSubalgebra →⋆ₐ[ℂ] (G →L[ℂ] G)) (hπ : IsNormalMap fun n => π n) {u : G}
    (h : ∀ ξ ξ' : S.boundedVectors X, π (innerN ξ ξ') u = 0) : u = 0 :=
  eq_zero_of_forall_innerN_apply_of_fixed (q := 1)
    (fun c _ hc => by
      rw [mul_one]
      refine hX (MulOpposite.unop_injective ?_)
      rw [map_zero, MulOpposite.unop_zero, hc])
    π hπ (by rw [map_one, one_apply_eq_self]) h


end StandardForm

namespace RelativeTensorProduct

open StandardForm

variable {Y : Bimodule N P} {X' : Bimodule M' N} {Y' : Bimodule N P'}
  (F : RelativeTensorProduct S X Y)

/-- If `N` acts injectively on `Y`, only the zero bounded vector gives zero elementary tensors
with all of `Y`. -/
theorem eq_zero_of_forall_tmul_eq_zero (hY : Function.Injective Y.left) {ξ : S.boundedVectors X}
    (h : ∀ η, F.tmul ξ η = 0) : ξ = 0 := by
  have h0 : innerN ξ ξ = 0 := by
    refine hY ?_
    rw [map_zero]
    refine ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun θ => ?_
    rw [← F.inner_tmul, h θ, inner_zero_left, zero_apply, inner_zero_right]
  refine Subtype.ext (norm_eq_zero.1 (mul_self_eq_zero.1 ?_))
  rw [← ContinuousLinearMap.norm_adjoint_comp_self, ← rep_innerN, h0, map_zero, norm_zero]

/-- Fusion on the right with a bimodule whose left action is injective is faithful. -/
theorem mapFirst_injective (F' : RelativeTensorProduct S X' Y)
    (hY : Function.Injective Y.left) {A A' : X.space →L[ℂ] X'.space} {hA hA'}
    (h : F.mapFirst F' A hA = F.mapFirst F' A' hA') : A = A' := by
  refine sub_eq_zero.1 (eq_zero_of_forall_comp_eq_zero (S := S) fun ξ => ?_)
  have h0 : S.boundedVectorsComp A hA ξ - S.boundedVectorsComp A' hA' ξ = 0 :=
    F'.eq_zero_of_forall_tmul_eq_zero hY fun η => by
      show F'.tmulₗ _ η = 0
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      show F'.tmul _ η = F'.tmul _ η
      rw [← F.mapFirst_tmul F', ← F.mapFirst_tmul F', h]
  rw [ContinuousLinearMap.sub_comp]
  exact congrArg Subtype.val h0

/-- Fusion on the left with a bimodule whose right action is injective is faithful. -/
theorem mapSecond_injective (F' : RelativeTensorProduct S X Y')
    (hX : Function.Injective X.right) {B B' : Y.space →L[ℂ] Y'.space} {hB hB'}
    (h : F.mapSecond F' B hB = F.mapSecond F' B' hB') : B = B' := by
  refine sub_eq_zero.1 (ContinuousLinearMap.ext fun η => ?_)
  refine eq_zero_of_forall_innerN_apply (S := S) hX Y'.left Y'.left_normal fun ξ ξ' => ?_
  refine ext_inner_left ℂ fun θ => ?_
  rw [inner_zero_right, ← F'.inner_tmul, sub_apply]
  have : F'.tmul ξ' (B η - B' η) = 0 := by
    show F'.tmulₗ ξ' (B η - B' η) = 0
    rw [map_sub, sub_eq_zero]
    show F'.tmul ξ' (B η) = F'.tmul ξ' (B' η)
    rw [← F.mapSecond_tmul F' B hB, ← F.mapSecond_tmul F' B' hB', h]
  rw [this, inner_zero_right]

end RelativeTensorProduct

end VonNeumannAlgebra
