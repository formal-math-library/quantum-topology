/-
Connes fusion with a tensor product one factor of which is a standard module.
-/
import Canon.Lemmas.VonNeumann.ConnesFusion.Invertible
import Canon.Lemmas.VonNeumann.ConnesFusion.TensorProduct
import Canon.Lemmas.VonNeumann.SpatialTensor.Unit

/-!
# Absorbing standard factors

Over `N₁ ⊗̄ N₂` let `X` be a tensor product whose first factor is the standard space of `N₁` as
a right module, and let `Y` be the standard space of `N₂` as a left module. Then `X ⊠ Y` is the
second factor `X₂` of `X`: operators of the first factor and of `Y` arrive there through the right
action of `N₂`, operators of the second factor in their place.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.exists_standardFactorEquiv`: this unitary.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor StandardForm

namespace RelativeTensorProduct

section StandardFactor

variable {H₁ H₂ K₁ K₂ G J : Type u}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
  {N₁ : VonNeumannAlgebra K₁} {N₂ : VonNeumannAlgebra K₂}
  {M₀ : VonNeumannAlgebra G} {P₀ : VonNeumannAlgebra J}
  {S₁ : StandardForm N₁} {S₂ : StandardForm N₂} {S : StandardForm (spatialTensor N₁ N₂)}
  {X₁ : Bimodule M₁ N₁} {X₂ : Bimodule M₂ N₂} {X : Bimodule M₀ (spatialTensor N₁ N₂)}
  {Y : Bimodule (spatialTensor N₁ N₂) P₀}

/-- **Standard factors are absorbed.** -/
theorem exists_standardFactorEquiv (F : RelativeTensorProduct S X Y)
    (u : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space)
    (hu₁ : ∀ x v, u (S.rep (leftFactor N₂ x) v) = leftAmp (S₁.rep x) (u v))
    (hu₂ : ∀ x v, u (S.rep (rightFactor N₁ x) v) = rightAmp (S₂.rep x) (u v))
    (hu₁' : ∀ y v, u ((S.right (leftFactor N₂ y)).unop v) = leftAmp (S₁.right y).unop (u v))
    (hu₂' : ∀ y v, u ((S.right (rightFactor N₁ y)).unop v) = rightAmp (S₂.right y).unop (u v))
    (a : X.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space)
    (ha₁ : ∀ y v, a ((X.right (leftFactor N₂ y)).unop v) = leftAmp (X₁.right y).unop (a v))
    (ha₂ : ∀ y v, a ((X.right (rightFactor N₁ y)).unop v) = rightAmp (X₂.right y).unop (a v))
    (U : S₁.space ≃ₗᵢ[ℂ] X₁.space)
    (hU : ∀ y v, U ((S₁.right y).unop v) = (X₁.right y).unop (U v))
    (W : S₂.space ≃ₗᵢ[ℂ] Y.space)
    (hW : ∀ y v, W (S₂.rep y v) = Y.left (rightFactor N₁ y) (W v)) :
    ∃ e : F.toBimodule.space ≃ₗᵢ[ℂ] X₂.space,
      (∀ m (c : X₁.space →L[ℂ] X₁.space) n t, (∀ w, a (X.left m w) = leftAmp c (a w)) →
        (∀ v, U (S₁.rep n v) = c (U v)) →
        (∀ v, W ((S₂.right t).unop v) = Y.left (leftFactor N₂ n) (W v)) →
          ∀ w, e (F.toBimodule.left m w) = (X₂.right t).unop (e w)) ∧
      (∀ m (b : X₂.space →L[ℂ] X₂.space), (∀ w, a (X.left m w) = rightAmp b (a w)) →
        (∀ y, b ∘L (X₂.right y).unop = (X₂.right y).unop ∘L b) →
          ∀ w, e (F.toBimodule.left m w) = b (e w)) ∧
      ∀ (c : Y.space →L[ℂ] Y.space) (T : F.toBimodule.space →L[ℂ] F.toBimodule.space) t,
        (∀ v, W ((S₂.right t).unop v) = c (W v)) →
        (∀ ξ η, T (F.tmul ξ η) = F.tmul ξ (c η)) →
          ∀ w, e (T w) = (X₂.right t).unop (e w) := by
  let U₀ : S₁.boundedVectors X₁ := ⟨(U : S₁.space →L[ℂ] X₁.space),
    mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun v => hU y v⟩
  let tb : S₁.boundedVectors X₁ → S₂.boundedVectors X₂ → S.boundedVectors X := fun ξ₁ ξ₂ =>
    ⟨_, tensor_mem_boundedVectors u hu₁' hu₂' a ha₁ ha₂ ξ₁ ξ₂⟩
  have htb : ∀ ξ₁ ξ₂ v, a ((tb ξ₁ ξ₂).1 v) = map ξ₁.1 ξ₂.1 (u v) := fun ξ₁ ξ₂ v =>
    a.apply_symm_apply _
  -- a vector `U n ⊗ ξ₂` of the first module moves `n` to the second
  have hbal : ∀ (ξ₁ : S₁.boundedVectors X₁) n ξ₂ η, (∀ v, U (S₁.rep n v) = ξ₁.1 v) →
      F.tmul (tb ξ₁ ξ₂) η = F.tmul (tb U₀ ξ₂) (Y.left (leftFactor N₂ n) η) := by
    intro ξ₁ n ξ₂ η hn
    refine F.tmul_balanced (tb U₀ ξ₂) (tb ξ₁ ξ₂) _ η (ContinuousLinearMap.ext fun v => a.injective ?_)
    show a ((tb ξ₁ ξ₂).1 v) = a ((tb U₀ ξ₂).1 (S.rep (leftFactor N₂ n) v))
    rw [htb, htb, hu₁, leftAmp_eq_map, ← ContinuousLinearMap.comp_apply (map U₀.1 ξ₂.1),
      ← HilbertTensor.map_comp, show U₀.1 ∘L S₁.rep n = ξ₁.1 from ContinuousLinearMap.ext hn]
    rfl
  have hone : innerN U₀ U₀ = 1 := by
    rw [S₁.innerN_eq_star_coord_mul U hU,
      S₁.coord_eq U hU (n := 1) fun v => by rw [map_one]; rfl, star_one, one_mul]
  let f : S₂.boundedVectors X₂ × S₂.space → F.toBimodule.space :=
    fun p => F.tmul (tb U₀ p.1) (W p.2)
  let g : S₂.boundedVectors X₂ × S₂.space → X₂.space :=
    fun p => (p.1 : S₂.space →L[ℂ] X₂.space) p.2
  have hfg : ∀ p q, ⟪f p, f q⟫_ℂ = ⟪g p, g q⟫_ℂ := fun p q => by
    rw [F.inner_tmul, innerN_tensor u hu₁ hu₂ a (htb _ _) (htb _ _), hone, map_mul,
      show leftFactor N₂ (1 : N₁.toStarSubalgebra) = 1 from map_one (leftFactorHom N₁ N₂).toStarAlgHom,
      map_one, one_mul, ← hW, W.inner_map_map, inner_rep_innerN]
  have hg : Dense (Submodule.span ℂ (Set.range g) : Set X₂.space) := by
    refine Dense.mono ?_ (Submodule.dense_iff_topologicalClosure_eq_top.2
      (topologicalClosure_boundedRange_eq_top S₂ X₂))
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ξ, v, rfl⟩
    exact Submodule.subset_span ⟨(ξ, v), rfl⟩
  have hf : Dense (Submodule.span ℂ (Set.range f) : Set F.toBimodule.space) := by
    refine (F.dense_span_tensor_first u a tb htb).mono (Submodule.span_mono ?_)
    rintro _ ⟨⟨⟨ξ₁, ξ₂⟩, η⟩, rfl⟩
    refine ⟨(ξ₂, W.symm (Y.left (leftFactor N₂ (S₁.coord U hU ξ₁)) η)), ?_⟩
    show F.tmul (tb U₀ ξ₂) (W (W.symm _)) = _
    rw [W.apply_symm_apply]
    exact (hbal ξ₁ _ ξ₂ η (S₁.apply_coord U hU ξ₁)).symm
  obtain ⟨e, he⟩ := exists_unitary_of_inner_eq f g hfg hf hg
  have hext : ∀ (A : F.toBimodule.space →L[ℂ] F.toBimodule.space)
      (B : X₂.space →L[ℂ] X₂.space),
      (∀ ξ v, e (A (F.tmul (tb U₀ ξ) (W v))) = B ((ξ : S₂.space →L[ℂ] X₂.space) v)) →
        ∀ w, e (A w) = B (e w) := fun A B h w => by
    refine congrFun (congrArg DFunLike.coe (ContinuousLinearMap.ext_on hf
      (f := (e.toContinuousLinearEquiv : F.toBimodule.space →L[ℂ] X₂.space) ∘L A)
      (g := B ∘L (e.toContinuousLinearEquiv : F.toBimodule.space →L[ℂ] X₂.space)) ?_)) w
    rintro _ ⟨p, rfl⟩
    show e (A (f p)) = B (e (f p))
    rw [he]
    exact h p.1 p.2
  refine ⟨e, fun m c n t hm hn ht => hext _ _ fun ξ v => ?_,
    fun m b hm hb => hext _ _ fun ξ v => ?_, fun c T t ht hT => hext _ _ fun ξ v => ?_⟩
  · let ξ₁ : S₁.boundedVectors X₁ := ⟨(U : S₁.space →L[ℂ] X₁.space) ∘L S₁.rep n,
      mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun w => by
        show U (S₁.rep n ((S₁.right y).unop w)) = (X₁.right y).unop (U (S₁.rep n w))
        rw [← hU, ← mul_apply_eq_comp (S₁.rep n),
          show S₁.rep n * (S₁.right y).unop = (S₁.right y).unop * S₁.rep n from
            S₁.toBimodule.left_right_comm n y, mul_apply_eq_comp]⟩
    rw [F.left_tmul m (tb U₀ ξ) (tb ξ₁ ξ) (W v) (ContinuousLinearMap.ext fun w => a.injective <| by
        show a ((tb ξ₁ ξ).1 w) = a (X.left m ((tb U₀ ξ).1 w))
        rw [hm, htb, htb, leftAmp_eq_map, ← ContinuousLinearMap.comp_apply (map c _),
          ← HilbertTensor.map_comp, show ξ₁.1 = c ∘L U₀.1 from ContinuousLinearMap.ext hn]
        rfl),
      hbal ξ₁ n ξ (W v) (fun _ => rfl), ← ht]
    exact (he (ξ, _)).trans (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 t) v)
  · let ξ' : S₂.boundedVectors X₂ := S₂.boundedVectorsComp b hb ξ
    rw [F.left_tmul m (tb U₀ ξ) (tb U₀ ξ') (W v) (ContinuousLinearMap.ext fun w => a.injective <| by
        show a ((tb U₀ ξ').1 w) = a (X.left m ((tb U₀ ξ).1 w))
        rw [hm, htb, htb, rightAmp_eq_map, ← ContinuousLinearMap.comp_apply (map _ b),
          ← HilbertTensor.map_comp]
        rfl)]
    exact he (ξ', v)
  · rw [hT, ← ht]
    exact (he (ξ, _)).trans (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 t) v)

end StandardFactor

end RelativeTensorProduct

end VonNeumannAlgebra
