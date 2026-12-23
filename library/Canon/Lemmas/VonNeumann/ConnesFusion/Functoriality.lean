import Canon.Lemmas.VonNeumann.ActionInstances
import Canon.Lemmas.VonNeumann.ConnesFusion.Construction
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Universal property and functoriality of Connes fusion

Any relative tensor product `F` of `X` and `Y` is the completion constructed in
`ConnesFusion.Construction`: its elementary tensors are bilinear and balanced, and a bilinear map
out of bounded vectors and `Y` that preserves the inner products of elementary tensors extends
uniquely to an isometry out of `F`.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.exists_lift`: the universal property.
* `VonNeumannAlgebra.RelativeTensorProduct.tmul_balanced`: `ξ n ⊠ η = ξ ⊠ n η`.
* `VonNeumannAlgebra.RelativeTensorProduct.mapFirst`, `mapSecond`: induced maps.
* `VonNeumannAlgebra.RelativeTensorProduct.exists_iso`: uniqueness up to a unitary isomorphism.
* `VonNeumannAlgebra.RelativeTensorProduct.exists_whiskerLeft`, `exists_whiskerRight`:
  whiskerings.
-/

universe u

open Filter Topology CategoryTheory
open scoped InnerProductSpace TensorProduct

noncomputable section

namespace VonNeumannAlgebra

attribute [local instance] opSort elementsStar elementsModule elementsAddCommMonoid elementsRing
  elementsSemiring elementsStarRing elementsAlgebra leftFunLike rightFunLike leftCoe rightCoe
  leftAlgHomClass rightAlgHomClass leftLinearMapClass rightLinearMapClass leftStarHomClass
  rightStarHomClass leftAddHomClass rightAddHomClass leftMulHomClass rightMulHomClass
  leftSMulHomClass rightSMulHomClass

open StandardForm

variable {H H' K L L' : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
  {M : VonNeumannAlgebra H} {M' : VonNeumannAlgebra H'}
  {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L} {P' : VonNeumannAlgebra L'}

/-- A bimodule isomorphism from a unitary that intertwines the two actions. -/
def Bimodule.isoOfUnitary {X X' : Bimodule M P} (e : X.space ≃ₗᵢ[ℂ] X'.space)
    (hl : ∀ x v, e (X.left x v) = X'.left x (e v))
    (hr : ∀ y v, e ((X.right y).unop v) = (X'.right y).unop (e v)) : X ≅ X' where
  hom := ⟨e.toContinuousLinearEquiv.toContinuousLinearMap,
    fun x => ContinuousLinearMap.ext fun v => hl x v,
    fun y => ContinuousLinearMap.ext fun v => hr y v⟩
  inv := ⟨e.symm.toContinuousLinearEquiv.toContinuousLinearMap,
    fun x => ContinuousLinearMap.ext fun v => e.injective <| by
      show e (e.symm (X'.left x v)) = e (X.left x (e.symm v))
      rw [hl, e.apply_symm_apply, e.apply_symm_apply],
    fun y => ContinuousLinearMap.ext fun v => e.injective <| by
      show e (e.symm ((X'.right y).unop v)) = e ((X.right y).unop (e.symm v))
      rw [hr, e.apply_symm_apply, e.apply_symm_apply]⟩
  hom_inv_id := Bimodule.Hom.ext (ContinuousLinearMap.ext fun v => e.symm_apply_apply v)
  inv_hom_id := Bimodule.Hom.ext (ContinuousLinearMap.ext fun v => e.apply_symm_apply v)

namespace RelativeTensorProduct

variable {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}
  (F : RelativeTensorProduct S X Y)

/-- A continuous linear map out of a relative tensor product is determined by its values on
elementary tensors. -/
theorem ext_tmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : F.toBimodule.space →L[ℂ] E} (h : ∀ ξ η, A (F.tmul ξ η) = B (F.tmul ξ η)) : A = B :=
  ContinuousLinearMap.ext_on F.dense_span (by rintro _ ⟨p, rfl⟩; exact h _ _)

/-- A vector orthogonal to all elementary tensors is zero. -/
theorem eq_of_inner_tmul {v w : F.toBimodule.space}
    (h : ∀ ξ η, ⟪F.tmul ξ η, v⟫_ℂ = ⟪F.tmul ξ η, w⟫_ℂ) : v = w := by
  refine ext_inner_left ℂ fun z => ?_
  have h' : innerSL ℂ v = innerSL ℂ w := F.ext_tmul fun ξ η => by
    simp only [innerSL_apply_apply]
    rw [← inner_conj_symm, h ξ η, inner_conj_symm]
  rw [← inner_conj_symm, ← innerSL_apply_apply ℂ v z, h', innerSL_apply_apply,
    inner_conj_symm]

/-- Elementary tensors are additive in the first variable. -/
theorem add_tmul (ξ ξ' : S.boundedVectors X) (η : Y.space) :
    F.tmul (ξ + ξ') η = F.tmul ξ η + F.tmul ξ' η :=
  F.eq_of_inner_tmul fun ζ θ => by
    simp [inner_add_right, F.inner_tmul, innerN_add_right]

/-- Elementary tensors are additive in the second variable. -/
theorem tmul_add (ξ : S.boundedVectors X) (η η' : Y.space) :
    F.tmul ξ (η + η') = F.tmul ξ η + F.tmul ξ η' :=
  F.eq_of_inner_tmul fun ζ θ => by
    simp [inner_add_right, F.inner_tmul]

/-- Elementary tensors are homogeneous in the first variable. -/
theorem smul_tmul (c : ℂ) (ξ : S.boundedVectors X) (η : Y.space) :
    F.tmul (c • ξ) η = c • F.tmul ξ η :=
  F.eq_of_inner_tmul fun ζ θ => by
    simp [inner_smul_right, F.inner_tmul, innerN_smul_right]

/-- Elementary tensors are homogeneous in the second variable. -/
theorem tmul_smul (c : ℂ) (ξ : S.boundedVectors X) (η : Y.space) :
    F.tmul ξ (c • η) = c • F.tmul ξ η :=
  F.eq_of_inner_tmul fun ζ θ => by
    simp [inner_smul_right, F.inner_tmul]

/-- Elementary tensors as a bilinear map. -/
def tmulₗ : S.boundedVectors X →ₗ[ℂ] Y.space →ₗ[ℂ] F.toBimodule.space :=
  LinearMap.mk₂ ℂ F.tmul F.add_tmul F.smul_tmul F.tmul_add F.tmul_smul

/-- Elementary tensors are balanced over `N`: `(ξ n) ⊠ η = ξ ⊠ (n η)`. -/
theorem tmul_balanced (ξ ξn : S.boundedVectors X) (n : N.toStarSubalgebra) (η : Y.space)
    (h : (ξn : S.space →L[ℂ] X.space) = ξ.1 ∘L S.rep n) :
    F.tmul ξn η = F.tmul ξ (Y.left n η) :=
  F.eq_of_inner_tmul fun ζ θ => by
    rw [F.inner_tmul, F.inner_tmul, ← mul_apply_eq_comp (Y.left _) (Y.left n), ← map_mul]
    congr 3
    refine S.rep_injective ?_
    rw [map_mul, rep_innerN, rep_innerN, h, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc]

/-- The norm of an elementary tensor is at most `‖ξ‖ ‖η‖`. -/
theorem norm_tmul_le (ξ : S.boundedVectors X) (η : Y.space) :
    ‖F.tmul ξ η‖ ≤ ‖(ξ : S.space →L[ℂ] X.space)‖ * ‖η‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ← inner_self_eq_norm_sq (𝕜 := ℂ), F.inner_tmul]
  refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_left ((Y.left _).le_opNorm η) (norm_nonneg η)).trans ?_
  have h := (Y.left_normal.1 _).trans (norm_innerN_le ξ ξ)
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖η‖)]

/-- A bilinear map that preserves the inner products of elementary tensors extends to an isometry
of the constructed completion. -/
theorem exists_lift_space {Z : Type u} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [CompleteSpace Z] (f : S.boundedVectors X →ₗ[ℂ] Y.space →ₗ[ℂ] Z)
    (hf : ∀ ξ ξ' η η', ⟪f ξ η, f ξ' η'⟫_ℂ = ⟪η, Y.left (innerN ξ ξ') η'⟫_ℂ) :
    ∃ Φ : ConnesFusion.Space S X Y →ₗᵢ[ℂ] Z,
      ∀ ξ η, Φ (ConnesFusion.tmul S X Y ξ η) = f ξ η := by
  let g := TensorProduct.lift f
  have heg : ∀ t u, ⟪g t, g u⟫_ℂ = S.gram X Y t u := by
    intro t u
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, inner_add_left, LinearMap.add_apply, ha, hb]
    | tmul ξ η =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, inner_add_right, ha, hb]
      | tmul ξ' η' => exact hf ξ ξ' η η'
  let g₁ : ConnesFusion.Pre S X Y →L[ℂ] Z :=
    (g ∘ₗ (ConnesFusion.toPre S X Y).symm.toLinearMap).mkContinuous 1 fun t => by
      rw [one_mul, norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
      exact le_of_eq (congrArg Real.sqrt (congrArg Complex.re (heg _ _)))
  let e : ConnesFusion.Pre S X Y →L[ℂ] ConnesFusion.Space S X Y := UniformSpace.Completion.toComplL
  have hd : DenseRange e := UniformSpace.Completion.denseRange_coe
  have hu : IsUniformInducing e := UniformSpace.Completion.isUniformInducing_coe _
  let Φ : ConnesFusion.Space S X Y →L[ℂ] Z := g₁.extend e
  have hΦ : ∀ t, Φ (ConnesFusion.vec S X Y t) = g t := fun t =>
    ContinuousLinearMap.extend_eq g₁ hd hu (ConnesFusion.toPre S X Y t)
  refine ⟨⟨Φ.toLinearMap, fun v => ?_⟩, fun ξ η => hΦ (ξ ⊗ₜ η)⟩
  refine (ConnesFusion.denseRange_vec S X Y).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) fun t => ?_
  show ‖Φ (ConnesFusion.vec S X Y t)‖ = _
  rw [hΦ, norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), heg,
    ConnesFusion.inner_vec]

/-- The unitary between the constructed completion and `F`. -/
theorem exists_equiv :
    ∃ e : ConnesFusion.Space S X Y ≃ₗᵢ[ℂ] F.toBimodule.space,
      ∀ ξ η, e (ConnesFusion.tmul S X Y ξ η) = F.tmul ξ η := by
  obtain ⟨Φ, hΦ⟩ := exists_lift_space F.tmulₗ fun ξ ξ' η η' =>
    F.inner_tmul ξ ξ' η η'
  have hsurj : Function.Surjective Φ := by
    have hc : IsClosed (Set.range Φ) := Φ.isometry.isClosedEmbedding.isClosed_range
    have hd : Dense (Set.range Φ) := by
      refine F.dense_span.mono ?_
      show _ ≤ LinearMap.range Φ.toLinearMap
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      exact ⟨_, hΦ p.1 p.2⟩
    exact fun v => (hc.closure_eq ▸ hd.closure_eq ▸ Set.mem_univ v : v ∈ Set.range Φ)
  exact ⟨LinearIsometryEquiv.ofSurjective Φ hsurj, hΦ⟩

/-- The unitary between the constructed completion and `F`, sending elementary tensors to
elementary tensors. -/
def equiv : ConnesFusion.Space S X Y ≃ₗᵢ[ℂ] F.toBimodule.space := F.exists_equiv.choose

/-- `equiv` on elementary tensors. -/
@[simp] theorem equiv_tmul (ξ η) : F.equiv (ConnesFusion.tmul S X Y ξ η) = F.tmul ξ η :=
  F.exists_equiv.choose_spec ξ η

/-- `equiv.symm` on elementary tensors. -/
@[simp] theorem equiv_symm_tmul (ξ η) :
    F.equiv.symm (F.tmul ξ η) = ConnesFusion.tmul S X Y ξ η := by
  rw [← equiv_tmul, LinearIsometryEquiv.symm_apply_apply]

/-- **Universal property.**  A bilinear map that preserves the inner products of elementary
tensors is induced by a linear isometry out of the relative tensor product. -/
theorem exists_lift {Z : Type u} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (f : S.boundedVectors X →ₗ[ℂ] Y.space →ₗ[ℂ] Z)
    (hf : ∀ ξ ξ' η η', ⟪f ξ η, f ξ' η'⟫_ℂ = ⟪η, Y.left (innerN ξ ξ') η'⟫_ℂ) :
    ∃ Φ : F.toBimodule.space →ₗᵢ[ℂ] Z, ∀ ξ η, Φ (F.tmul ξ η) = f ξ η := by
  obtain ⟨Φ, hΦ⟩ := exists_lift_space f hf
  refine ⟨Φ.comp F.equiv.symm.toLinearIsometry, fun ξ η => ?_⟩
  show Φ (F.equiv.symm (F.tmul ξ η)) = _
  rw [equiv_symm_tmul, hΦ]

variable {X' : Bimodule M' N} (F' : RelativeTensorProduct S X' Y)

/-- The map of relative tensor products induced by a map of the first factor that commutes with
the right actions. -/
def mapFirst (A : X.space →L[ℂ] X'.space)
    (hA : ∀ y, A ∘L (X.right y).unop = (X'.right y).unop ∘L A) :
    F.toBimodule.space →L[ℂ] F'.toBimodule.space :=
  F'.equiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L ConnesFusion.mapLeft Y A hA ∘L
    F.equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- `mapFirst` on elementary tensors. -/
@[simp] theorem mapFirst_tmul (A : X.space →L[ℂ] X'.space) (hA) (ξ η) :
    F.mapFirst F' A hA (F.tmul ξ η) = F'.tmul (S.boundedVectorsComp A hA ξ) η := by
  simp [mapFirst]

/-- The norm of `mapFirst`. -/
theorem norm_mapFirst_le (A : X.space →L[ℂ] X'.space) (hA) : ‖F.mapFirst F' A hA‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
  simp only [mapFirst, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.le_of_opNorm_le _ (ConnesFusion.norm_mapLeft_le Y A hA) _).trans
    (le_of_eq ?_)
  rw [LinearIsometryEquiv.norm_map]

variable {Y' : Bimodule N P'} (F'' : RelativeTensorProduct S X Y')

/-- The map of relative tensor products induced by a map of the second factor that commutes with
the left actions. -/
def mapSecond (B : Y.space →L[ℂ] Y'.space)
    (hB : ∀ n, B ∘L Y.left n = Y'.left n ∘L B) :
    F.toBimodule.space →L[ℂ] F''.toBimodule.space :=
  F''.equiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L ConnesFusion.mapRight X B hB ∘L
    F.equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- `mapSecond` on elementary tensors. -/
@[simp] theorem mapSecond_tmul (B : Y.space →L[ℂ] Y'.space) (hB) (ξ η) :
    F.mapSecond F'' B hB (F.tmul ξ η) = F''.tmul ξ (B η) := by
  simp [mapSecond]

/-- The left action is the map induced by the left action of `X`. -/
theorem left_tmul_comp (x : M.toStarSubalgebra) (ξ η) :
    F.toBimodule.left x (F.tmul ξ η) =
      F.tmul (S.boundedVectorsComp (X.left x) (ConnesFusion.left_comp_right X x) ξ) η :=
  F.left_tmul x ξ _ η rfl

variable (G : RelativeTensorProduct S X Y)

/-- **Uniqueness.**  Two relative tensor products of the same bimodules are isomorphic by a
unitary matching the elementary tensors, and only by that map. -/
theorem exists_iso :
    ∃ e : F.toBimodule.space ≃ₗᵢ[ℂ] G.toBimodule.space,
      (∀ ξ η, e (F.tmul ξ η) = G.tmul ξ η) ∧
      ∃ i : F.toBimodule ≅ G.toBimodule, ∀ v, i.hom.toCLM v = e v := by
  let e := F.equiv.symm.trans G.equiv
  have he : ∀ ξ η, e (F.tmul ξ η) = G.tmul ξ η := fun ξ η => by simp [e]
  refine ⟨e, he, Bimodule.isoOfUnitary e (fun x v => ?_) (fun y v => ?_), fun v => rfl⟩
  · have h : e.toContinuousLinearEquiv.toContinuousLinearMap ∘L F.toBimodule.left x =
        G.toBimodule.left x ∘L e.toContinuousLinearEquiv.toContinuousLinearMap :=
      F.ext_tmul fun ξ η => by
        show e (F.toBimodule.left x (F.tmul ξ η)) = G.toBimodule.left x (e (F.tmul ξ η))
        rw [F.left_tmul_comp, he, he, G.left_tmul_comp]
    exact DFunLike.congr_fun h v
  · have h : e.toContinuousLinearEquiv.toContinuousLinearMap ∘L (F.toBimodule.right y).unop =
        (G.toBimodule.right y).unop ∘L e.toContinuousLinearEquiv.toContinuousLinearMap :=
      F.ext_tmul fun ξ η => by
        show e ((F.toBimodule.right y).unop (F.tmul ξ η)) =
          (G.toBimodule.right y).unop (e (F.tmul ξ η))
        rw [F.tmul_right, he, he, G.tmul_right]
    exact DFunLike.congr_fun h v

variable {X₁ : Bimodule M N} {Y₁ : Bimodule N P}

/-- Left whiskering `X ◁ h` exists and is determined by `ξ ⊠ η ↦ ξ ⊠ h η`. -/
theorem exists_whiskerLeft (F₁ : RelativeTensorProduct S X Y₁) (h : Y ⟶ Y₁) :
    ∃! f : F.toBimodule ⟶ F₁.toBimodule,
      ∀ ξ η, f.toCLM (F.tmul ξ η) = F₁.tmul ξ (h.toCLM η) := by
  refine ⟨⟨F.mapSecond F₁ h.toCLM h.comp_left, fun x => F.ext_tmul fun ξ η => ?_,
    fun z => F.ext_tmul fun ξ η => ?_⟩, fun ξ η => F.mapSecond_tmul F₁ _ _ ξ η,
    fun f hf => Bimodule.Hom.ext (F.ext_tmul fun ξ η => by rw [hf, mapSecond_tmul])⟩
  · simp only [ContinuousLinearMap.comp_apply, F.left_tmul_comp, mapSecond_tmul,
      F₁.left_tmul_comp]
  · simp only [ContinuousLinearMap.comp_apply, F.tmul_right, mapSecond_tmul, F₁.tmul_right]
    exact congrArg _ (DFunLike.congr_fun (h.comp_right z) η)

/-- Right whiskering `g ▷ Y` exists and is determined by `ξ ⊠ η ↦ g ξ ⊠ η`. -/
theorem exists_whiskerRight (F₁ : RelativeTensorProduct S X₁ Y) (g : X ⟶ X₁) :
    ∃! f : F.toBimodule ⟶ F₁.toBimodule,
      ∀ ξ η, f.toCLM (F.tmul ξ η) =
        F₁.tmul (S.boundedVectorsComp g.toCLM g.comp_right ξ) η := by
  refine ⟨⟨F.mapFirst F₁ g.toCLM g.comp_right, fun x => F.ext_tmul fun ξ η => ?_,
    fun z => F.ext_tmul fun ξ η => ?_⟩, fun ξ η => F.mapFirst_tmul F₁ _ _ ξ η,
    fun f hf => Bimodule.Hom.ext (F.ext_tmul fun ξ η => by rw [hf, mapFirst_tmul])⟩
  · simp only [ContinuousLinearMap.comp_apply, F.left_tmul_comp, mapFirst_tmul,
      F₁.left_tmul_comp]
    refine congrArg (fun ζ => F₁.tmul ζ η) (Subtype.ext ?_)
    simp only [coe_boundedVectorsComp, ← ContinuousLinearMap.comp_assoc, g.comp_left]
  · simp only [ContinuousLinearMap.comp_apply, F.tmul_right, mapFirst_tmul, F₁.tmul_right]

end RelativeTensorProduct

end VonNeumannAlgebra
