import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.SeriesMap
import Canon.Published3.QuantumGroup.SeriesAction
import Canon.Published3.QuantumGroup.WeightOperator

/-!
# The two factors of an R-matrix on weight representations

On a tensor product `V ⊗ W` of weight representations an R-matrix is the product of the Cartan
factor, a scalar on each pair of weights, and a series `∑ θ a b • (E_a ⊗ F_b)` of monomials. The
operators by which these two act are the official ones: the operator of a function of two weights,
and the action of a series with terms in the tensor product of two algebras.

## Main results

* `Published3.Links.SeriesOperators.cartanOperator_eq_weightOperator`
* `Published3.Links.SeriesOperators.seriesOperator_eq_seriesAction`
-/

universe u v w

open TensorProduct

namespace Published3.Links.SeriesOperators

/-- The operator of a function of two weights multiplies a tensor of weight vectors by its value. -/
theorem weightOperator_tmul {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {𝒱 : ι → Submodule R V} (hV : DirectSum.IsInternal 𝒱) {𝒲 : κ → Submodule R W}
    (hW : DirectSum.IsInternal 𝒲) (f : ι → κ → R) {μ : ι} {ν : κ} (v : 𝒱 μ) (w : 𝒲 ν) :
    weightOperator hV hW f ((v : V) ⊗ₜ (w : W)) = f μ ν • ((v : V) ⊗ₜ[R] (w : W)) := by
  have hv : (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒱) hV).symm v =
      DirectSum.lof R ι (fun μ => 𝒱 μ) μ v :=
    (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_lof _ _ v).symm
  have hw : (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒲) hW).symm w =
      DirectSum.lof R κ (fun μ => 𝒲 μ) ν w :=
    (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_lof _ _ w).symm
  simp only [weightOperator, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.symm_apply_eq, map_smul]
  simp only [LinearEquiv.trans_apply, congr_tmul, hv, hw, directSum_lof_tmul_lof]
  rw [DFinsupp.mapRange.linearMap_apply, DirectSum.lof, DFinsupp.lsingle_apply,
    DFinsupp.mapRange_single]
  exact map_smul (DirectSum.lof R (ι × κ) (fun p => 𝒱 p.1 ⊗[R] 𝒲 p.2) (μ, ν)) (f μ ν) (v ⊗ₜ w)

variable {I : Type w} {D : Canon.CartanDatum I} {X : Type v} [AddCommGroup X]
  {R : Canon.RootDatum D X} {S : Type u} [CommRing S] {q : Sˣ}
  (V W : Canon.WeightRepresentation R q)

/-- A weight representation is the direct sum of its weight spaces. -/
theorem isInternal_weightSpace [DecidableEq X] : DirectSum.IsInternal V.weightSpace :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨V.weightSpace_indep, V.iSup_weightSpace⟩

/-- **The Cartan factor.** The operator that is `κ μ ν` on the tensors of weights `μ` and `ν` is the
official operator of the function `κ` of two weights. -/
theorem cartanOperator_eq_weightOperator [DecidableEq X] (κ : X → X → Sˣ) :
    V.cartanOperator W κ = weightOperator (isInternal_weightSpace V) (isInternal_weightSpace W)
      fun μ ν => (κ μ ν : S) :=
  V.ext_tensor W fun _ _ v hv w hw => by
    rw [V.cartanOperator_tmul W κ hv hw, weightOperator_tmul _ _ _ ⟨v, hv⟩ ⟨w, hw⟩]

section Series

variable (θ : List I → List I →₀ S) {U U' : Type*} [Ring U] [Algebra S U] [Ring U'] [Algebra S U']
  (ρ : U →ₐ[S] Module.End S V.space) (σ : U' →ₐ[S] Module.End S W.space) {e : I → U} {f : I → U'}

/-- The term of the series for the word `a` acts as the term of the official series. -/
private theorem endTensorEndAlgHom_term (he : ∀ i, ρ (e i) = V.E i) (hf : ∀ i, σ (f i) = W.F i)
    (a : List I) : Module.endTensorEndAlgHom (R := S) (S := S) (A := S)
      (Algebra.TensorProduct.map ρ σ ((θ a).sum fun b r =>
        r • ((a.map e).prod ⊗ₜ[S] (b.map f).prod))) =
      (θ a).sum fun b r => r • TensorProduct.map (V.monomialE a) (W.monomialF b) := by
  have hE : ρ (a.map e).prod = V.monomialE a := by
    simp [map_list_prod, Canon.WeightRepresentation.monomialE, Function.comp_def, he]
  have hF : ∀ b : List I, σ (b.map f).prod = W.monomialF b := fun b => by
    simp [map_list_prod, Canon.WeightRepresentation.monomialF, Function.comp_def, hf]
  simp only [Finsupp.sum, map_sum, map_smul, Algebra.TensorProduct.map_tmul, hE, hF]
  rfl

/-- **The action of a series.** Let `U` and `U'` be algebras that act on `V` and `W`, with elements
`e i` and `f i` that act as `E i` and `F i`. The value of the series `θ` on `V ⊗ W` is the action of
the series with the terms `∑ θ a b • (e_a ⊗ f_b)`, one for each word `a`. -/
theorem seriesOperator_eq_seriesAction (he : ∀ i, ρ (e i) = V.E i) (hf : ∀ i, σ (f i) = W.F i)
    (hΘ) : V.seriesOperator W θ = seriesAction ρ σ
      (Θ := fun a => (θ a).sum fun b r => r • ((a.map e).prod ⊗ₜ[S] (b.map f).prod)) hΘ := by
  obtain ⟨g, hg⟩ := Module.Finite.fg_top (R := S) (M := V.space ⊗[S] W.space)
  simp only [endTensorEndAlgHom_term V W θ ρ σ he hf] at hΘ
  have hfin : {a | ((θ a).sum fun b r =>
      r • TensorProduct.map (V.monomialE a) (W.monomialF b)) ≠ 0}.Finite :=
    (g.finite_toSet.biUnion fun t _ => hΘ t).subset fun a ha => by
      by_contra h
      simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_not] at h
      exact ha (LinearMap.ext_on hg fun t ht => h t ht)
  refine LinearMap.ext fun t => ?_
  change _ = ∑ᶠ a, _
  simp only [endTensorEndAlgHom_term V W θ ρ σ he hf]
  exact map_finsum (LinearMap.applyₗ t) hfin

/-- If the simple roots are linearly independent, every series acts. -/
theorem finite_setOf_seriesAction_term_ne_zero (hinj : Function.Injective R.rootHom)
    (he : ∀ i, ρ (e i) = V.E i) (hf : ∀ i, σ (f i) = W.F i) (t : V.space ⊗[S] W.space) :
    {a | Module.endTensorEndAlgHom (R := S) (S := S) (A := S) (Algebra.TensorProduct.map ρ σ
      ((θ a).sum fun b r => r • ((a.map e).prod ⊗ₜ[S] (b.map f).prod))) t ≠ 0}.Finite := by
  obtain ⟨s, hs⟩ := V.exists_monomialE_support hinj
  refine s.finite_toSet.subset fun a ha => ?_
  by_contra h
  exact ha (by rw [endTensorEndAlgHom_term V W θ ρ σ he hf, hs a h]; simp)

end Series

end Published3.Links.SeriesOperators
