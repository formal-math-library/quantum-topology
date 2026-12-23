/-
Connes fusion and amplifications.
-/
import Canon.Lemmas.VonNeumann.ConnesFusion.TensorProduct

/-!
# Fusion of an amplified bimodule

If `X` is `E ⊗ X₀` with the right action on the second factor, then `X ⊠ Y` is `E ⊗ (X₀ ⊠ Y)`,
`(v ⊗ ξ) ⊠ η` being `v ⊗ (ξ ⊠ η)`, and the unitary respects operators on either factor.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.exists_amplifiedEquiv`: this unitary.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor StandardForm

variable {H H₁ K L E : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace H] [CompleteSpace K] in
/-- A projection on the first factor is the sum of the slices along an orthonormal basis of its
range. -/
theorem HilbertTensor.map_sum_rankOne [CompleteSpace H] [CompleteSpace K] {ι : Type*} [Fintype ι]
    (b : ι → H) (t : HilbertTensor H K) :
    map (∑ i, InnerProductSpace.rankOne ℂ (b i) (b i)) (1 : K →L[ℂ] K) t =
      ∑ i, tensorVector (b i) (ContinuousLinearMap.adjoint (tensorCLM (K := K) (b i)) t) := by
  refine Eq.trans (DFunLike.congr_fun (HilbertTensor.ext
    (f := map (∑ i, InnerProductSpace.rankOne ℂ (b i) (b i)) (1 : K →L[ℂ] K))
    (g := ∑ i, tensorCLM (K := K) (b i) ∘L ContinuousLinearMap.adjoint (tensorCLM (K := K) (b i)))
    fun v x => ?_) t) (by simp)
  have h : ∀ i, ContinuousLinearMap.adjoint (tensorCLM (K := K) (b i)) (tensorVector v x) =
      ⟪b i, v⟫_ℂ • x := fun i => ext_inner_left ℂ fun y => by
    rw [ContinuousLinearMap.adjoint_inner_right, tensorCLM_apply, inner_tensorVector,
      inner_smul_right]
  rw [map_tensorVector, one_apply_eq_self, sum_apply, sum_apply, ← tensorCLM_apply, map_sum,
    sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply, h, InnerProductSpace.rankOne_apply, tensorCLM_apply,
    tensorCLM_apply, smul_tensorVector, tensorVector_smul]

variable {M : VonNeumannAlgebra H} {M₀ : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra K}
  {P : VonNeumannAlgebra L}

namespace RelativeTensorProduct

variable {S : StandardForm N} {X : Bimodule M N} {X₀ : Bimodule M₀ N} {Y : Bimodule N P}

/-- The tensors `(v ⊗ ξ) ⊠ η` are total in the fusion of an amplified bimodule. -/
theorem dense_span_amplified (F : RelativeTensorProduct S X Y)
    (a : X.space ≃ₗᵢ[ℂ] HilbertTensor E X₀.space)
    (ha : ∀ y v, a ((X.right y).unop v) = rightAmp (X₀.right y).unop (a v))
    (mk : E → S.boundedVectors X₀ → S.boundedVectors X)
    (hmk : ∀ v ξ w, a ((mk v ξ).1 w) = tensorVector v (ξ.1 w)) :
    Dense (Submodule.span ℂ (Set.range fun p : E × (S.boundedVectors X₀ × Y.space) =>
      F.tmul (mk p.1 p.2.1) p.2.2) : Set F.toBimodule.space) := by
  classical
  let ins : E → (X₀.space →L[ℂ] X.space) := fun v =>
    (a.symm.toContinuousLinearEquiv : HilbertTensor E X₀.space →L[ℂ] X.space) ∘L
      tensorCLM (K := X₀.space) v
  have hins : ∀ v x, a (ins v x) = tensorVector v x := fun v x => a.apply_symm_apply _
  have hinsR : ∀ v y, ins v ∘L (X₀.right y).unop = (X.right y).unop ∘L ins v := fun v y =>
    ContinuousLinearMap.ext fun x => a.injective <| by
      show a (ins v ((X₀.right y).unop x)) = a ((X.right y).unop (ins v x))
      rw [ha, hins, hins, rightAmp_tensorVector]
  let f : E × (S.boundedVectors X₀ × Y.space) → F.toBimodule.space := fun p =>
    F.tmul (mk p.1 p.2.1) p.2.2
  let V := (Submodule.span ℂ (Set.range f)).topologicalClosure
  have hVc : IsClosed (V : Set F.toBimodule.space) := Submodule.isClosed_topologicalClosure _
  intro w
  show w ∈ (V : Set F.toBimodule.space)
  refine closure_minimal (Submodule.span_le.2 ?_) hVc (F.dense_span w)
  rintro _ ⟨⟨ξ, η⟩, rfl⟩
  let U : Finset E → Submodule ℂ E := fun s => Submodule.span ℂ (s : Set E)
  have hU : Monotone U := fun s t h => Submodule.span_mono (Finset.coe_subset.2 h)
  have htop : ⊤ ≤ (⨆ s, U s).topologicalClosure := fun x _ => Submodule.le_topologicalClosure _
    (le_iSup U {x} (Submodule.subset_span (Finset.mem_singleton_self x)))
  let b : ∀ s, OrthonormalBasis (Fin (Module.finrank ℂ (U s))) ℂ (U s) := fun s =>
    stdOrthonormalBasis ℂ (U s)
  let Pr : Finset E → (X.space →L[ℂ] X.space) := fun s =>
    (a.symm.toContinuousLinearEquiv : HilbertTensor E X₀.space →L[ℂ] X.space) ∘L
      HilbertTensor.map (U s).starProjection (1 : X₀.space →L[ℂ] X₀.space) ∘L
        (a.toContinuousLinearEquiv : X.space →L[ℂ] HilbertTensor E X₀.space)
  have hPc : ∀ s y, Pr s ∘L (X.right y).unop = (X.right y).unop ∘L Pr s := fun s y =>
    ContinuousLinearMap.ext fun v => a.injective <| by
      show a (a.symm (HilbertTensor.map _ _ (a ((X.right y).unop v)))) =
        a ((X.right y).unop (a.symm (HilbertTensor.map _ _ (a v))))
      rw [ha, ha, a.apply_symm_apply, a.apply_symm_apply, rightAmp_eq_map,
        ← mul_apply_eq_comp (HilbertTensor.map _ _),
        ← mul_apply_eq_comp (HilbertTensor.map (1 : E →L[ℂ] E) _),
        ← HilbertTensor.map_mul, ← HilbertTensor.map_mul, mul_one, one_mul, mul_one, one_mul]
  have hPn : ∀ s, ‖Pr s‖ ≤ 1 := fun s => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun v => by
      show ‖a.symm (HilbertTensor.map _ _ (a v))‖ ≤ 1 * ‖v‖
      rw [LinearIsometryEquiv.norm_map, ← a.norm_map v]
      exact ContinuousLinearMap.le_of_opNorm_le _ ((norm_map_le _ _).trans
        (mul_le_one₀ (U s).starProjection_norm_le (norm_nonneg _)
          ContinuousLinearMap.norm_id_le)) _
  have hP0 : ∀ v, Tendsto (fun s => Pr s v - v) atTop (𝓝 0) := fun v => by
    have h := (tendsto_map_sub (fun s => (U s).starProjection)
      (fun _ : PUnit.{u + 1} => (1 : X₀.space →L[ℂ] X₀.space))
      (fun s => (U s).starProjection_norm_le) (fun _ => ContinuousLinearMap.norm_id_le)
      (l := atTop) (l' := pure PUnit.unit)
      (fun x => tendsto_sub_nhds_zero_iff.2 (Submodule.starProjection_tendsto_self U hU x htop))
      (fun x => by simp) (a v)).comp
        (tendsto_id.prodMk (tendsto_const_pure (b := PUnit.unit.{u + 1})))
    have h' := (a.symm.continuous.tendsto 0).comp h
    rw [map_zero] at h'
    refine h'.congr fun s => ?_
    show a.symm (HilbertTensor.map _ _ (a v) - a v) = Pr s v - v
    rw [map_sub, a.symm_apply_apply]
    rfl
  have hlim : Tendsto (fun s => F.tmul (S.boundedVectorsComp (Pr s) (hPc s) ξ) η) atTop
      (𝓝 (F.tmul ξ η)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine (F.tendsto_tmul_zero (fun s => S.boundedVectorsComp (Pr s) (hPc s) ξ - ξ)
      (r := 2 * ‖ξ.1‖) (fun s => ?_) (fun u => hP0 (ξ.1 u)) η).congr fun s => ?_
    · refine (norm_sub_le _ _).trans ?_
      rw [coe_boundedVectorsComp, two_mul]
      exact add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hPn s))) le_rfl
    · exact LinearMap.map_sub₂ F.tmulₗ _ _ η
  refine hVc.mem_of_tendsto hlim (Eventually.of_forall fun s => ?_)
  have hadj : ∀ v y, ContinuousLinearMap.adjoint (ins v) ∘L (X.right y).unop =
      (X₀.right y).unop ∘L ContinuousLinearMap.adjoint (ins v) := fun v y => by
    have h := congrArg (fun A => ContinuousLinearMap.adjoint A) (hinsR v (star y))
    simp only [ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint,
      map_star, MulOpposite.unop_star, star_star] at h
    exact h.symm
  have hsum : S.boundedVectorsComp (Pr s) (hPc s) ξ = ∑ i, mk (b s i)
      (S.boundedVectorsComp (ContinuousLinearMap.adjoint (ins (b s i))) (hadj _) ξ) := by
    refine Subtype.ext (ContinuousLinearMap.ext fun w => a.injective ?_)
    rw [AddSubmonoidClass.coe_finsetSum, sum_apply, map_sum]
    simp only [hmk]
    show a (a.symm (HilbertTensor.map _ _ (a (ξ.1 w)))) = _
    rw [a.apply_symm_apply, (b s).starProjection_eq_sum_rankOne, HilbertTensor.map_sum_rankOne]
    refine Finset.sum_congr rfl fun i _ => congrArg (tensorVector _) ?_
    refine ext_inner_left ℂ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, coe_boundedVectorsComp,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ← a.inner_map_map, hins, tensorCLM_apply]
  rw [hsum, show F.tmul (∑ i, _) η = F.tmulₗ.flip η (∑ i, _) from rfl, map_sum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(_, _, η), rfl⟩)

/-- The unitary sending `(v ⊗ ξ) ⊠ η` to `v ⊗ (ξ ⊠ η)`. -/
theorem exists_amplifiedEquiv_tmul (F : RelativeTensorProduct S X Y)
    (F₀ : RelativeTensorProduct S X₀ Y) (a : X.space ≃ₗᵢ[ℂ] HilbertTensor E X₀.space)
    (ha : ∀ y v, a ((X.right y).unop v) = rightAmp (X₀.right y).unop (a v))
    (mk : E → S.boundedVectors X₀ → S.boundedVectors X)
    (hmk : ∀ v ξ w, a ((mk v ξ).1 w) = tensorVector v (ξ.1 w)) :
    ∃ e : F.toBimodule.space ≃ₗᵢ[ℂ] HilbertTensor E F₀.toBimodule.space,
      ∀ v ξ η, e (F.tmul (mk v ξ) η) = tensorVector v (F₀.tmul ξ η) := by
  let f : E × (S.boundedVectors X₀ × Y.space) → F.toBimodule.space := fun p =>
    F.tmul (mk p.1 p.2.1) p.2.2
  let g : E × (S.boundedVectors X₀ × Y.space) → HilbertTensor E F₀.toBimodule.space := fun p =>
    tensorVector p.1 (F₀.tmul p.2.1 p.2.2)
  have hfg : ∀ p q, ⟪f p, f q⟫_ℂ = ⟪g p, g q⟫_ℂ := fun p q => by
    have h : innerN (mk p.1 p.2.1) (mk q.1 q.2.1) =
        ⟪p.1, q.1⟫_ℂ • innerN p.2.1 q.2.1 := S.rep_injective <| by
      rw [map_smul, rep_innerN, rep_innerN]
      refine ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun u => ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, smul_apply,
        inner_smul_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        ← a.inner_map_map, hmk, hmk, inner_tensorVector]
    rw [F.inner_tmul, h, map_smul, smul_apply, inner_smul_right, inner_tensorVector, F₀.inner_tmul]
  have hg : Dense (Submodule.span ℂ (Set.range g) :
      Set (HilbertTensor E F₀.toBimodule.space)) := by
    refine (dense_span_of_dense (s := Set.univ) (by rw [Submodule.span_univ]; exact dense_univ)
      F₀.dense_span).mono (Submodule.span_mono ?_)
    rintro _ ⟨v, -, _, ⟨q, rfl⟩, rfl⟩
    exact ⟨(v, q), rfl⟩
  have hf : Dense (Submodule.span ℂ (Set.range f) : Set F.toBimodule.space) :=
    F.dense_span_amplified a ha mk hmk
  obtain ⟨e, he⟩ := exists_unitary_of_inner_eq f g hfg hf hg
  exact ⟨e, fun v ξ η => he (v, ξ, η)⟩

/-- **Fusion commutes with amplification.** -/
theorem exists_amplifiedEquiv (F : RelativeTensorProduct S X Y)
    (F₀ : RelativeTensorProduct S X₀ Y) (a : X.space ≃ₗᵢ[ℂ] HilbertTensor E X₀.space)
    (ha : ∀ y v, a ((X.right y).unop v) = rightAmp (X₀.right y).unop (a v)) :
    ∃ e : F.toBimodule.space ≃ₗᵢ[ℂ] HilbertTensor E F₀.toBimodule.space,
      (∀ m (p : E →L[ℂ] E), (∀ v, a (X.left m v) = leftAmp p (a v)) →
        ∀ w, e (F.toBimodule.left m w) = leftAmp p (e w)) ∧
      (∀ m m₀, (∀ v, a (X.left m v) = rightAmp (X₀.left m₀) (a v)) →
        ∀ w, e (F.toBimodule.left m w) = rightAmp (F₀.toBimodule.left m₀) (e w)) ∧
      ∀ (T : F.toBimodule.space →L[ℂ] F.toBimodule.space)
        (T₀ : F₀.toBimodule.space →L[ℂ] F₀.toBimodule.space) (B : Y.space →L[ℂ] Y.space),
        (∀ ξ η, T (F.tmul ξ η) = F.tmul ξ (B η)) →
        (∀ ξ η, T₀ (F₀.tmul ξ η) = F₀.tmul ξ (B η)) →
          ∀ w, e (T w) = rightAmp T₀ (e w) := by
  let ins : E → (X₀.space →L[ℂ] X.space) := fun v =>
    (a.symm.toContinuousLinearEquiv : HilbertTensor E X₀.space →L[ℂ] X.space) ∘L
      tensorCLM (K := X₀.space) v
  have hins : ∀ v x, a (ins v x) = tensorVector v x := fun v x => a.apply_symm_apply _
  have hinsR : ∀ v y, ins v ∘L (X₀.right y).unop = (X.right y).unop ∘L ins v := fun v y =>
    ContinuousLinearMap.ext fun x => a.injective <| by
      show a (ins v ((X₀.right y).unop x)) = a ((X.right y).unop (ins v x))
      rw [ha, hins, hins, rightAmp_tensorVector]
  let mk : E → S.boundedVectors X₀ → S.boundedVectors X := fun v ξ =>
    S.boundedVectorsComp (ins v) (hinsR v) ξ
  have hmk : ∀ v ξ w, a ((mk v ξ).1 w) = tensorVector v (ξ.1 w) := fun v ξ w => hins v _
  obtain ⟨e, he⟩ := F.exists_amplifiedEquiv_tmul F₀ a ha mk hmk
  have hext : ∀ (A : F.toBimodule.space →L[ℂ] F.toBimodule.space)
      (B : HilbertTensor E F₀.toBimodule.space →L[ℂ] HilbertTensor E F₀.toBimodule.space),
      (∀ v ξ η, e (A (F.tmul (mk v ξ) η)) = B (tensorVector v (F₀.tmul ξ η))) →
        ∀ w, e (A w) = B (e w) := fun A B h w => by
    refine congrFun (congrArg DFunLike.coe (ContinuousLinearMap.ext_on
      (F.dense_span_amplified a ha mk hmk)
      (f := (e.toContinuousLinearEquiv :
        F.toBimodule.space →L[ℂ] HilbertTensor E F₀.toBimodule.space) ∘L A)
      (g := B ∘L (e.toContinuousLinearEquiv :
        F.toBimodule.space →L[ℂ] HilbertTensor E F₀.toBimodule.space)) ?_)) w
    rintro _ ⟨⟨v, ξ, η⟩, rfl⟩
    show e (A (F.tmul (mk v ξ) η)) = B (e (F.tmul (mk v ξ) η))
    rw [he, h]
  refine ⟨e, fun m p hm => hext _ _ fun v ξ η => ?_, fun m m₀ hm => hext _ _ fun v ξ η => ?_,
    fun T T₀ B hT hT₀ => hext _ _ fun v ξ η => ?_⟩
  · rw [F.left_tmul m (mk v ξ) (mk (p v) ξ) η
      (ContinuousLinearMap.ext fun w => a.injective (by
        rw [ContinuousLinearMap.comp_apply, hm, hmk, hmk, leftAmp_tensorVector])),
      leftAmp_tensorVector, he]
  · rw [F.left_tmul m (mk v ξ) (mk v
      (S.boundedVectorsComp (X₀.left m₀) (ConnesFusion.left_comp_right X₀ m₀) ξ)) η
      (ContinuousLinearMap.ext fun w => a.injective (by
        rw [ContinuousLinearMap.comp_apply, hm, hmk, hmk, rightAmp_tensorVector]
        rfl)),
      rightAmp_tensorVector, F₀.left_tmul_comp, he]
  · rw [hT, rightAmp_tensorVector, hT₀, he]

end RelativeTensorProduct

end VonNeumannAlgebra

end
