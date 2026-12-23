/-
Spatial tensor products of algebras on separable spaces.
-/
import Canon.Lemmas.VonNeumann.SpatialTensor.StandardForm

/-!
# Separability and spatial tensor products

The Hilbert tensor product of separable spaces is separable. Isomorphisms of the factors give one
of spatial tensor products, so two standard forms of algebras that are isomorphic to algebras on
separable spaces have a tensor product.

## Main results

* `VonNeumannAlgebra.HilbertTensor.separableSpace`: separability.
* `VonNeumannAlgebra.NormalStarAlgHom.exists_bijective_tensor`: tensor products of isomorphisms.
* `VonNeumannAlgebra.StandardForm.exists_tensor_of_bijective`: the standard form.
-/

universe u

open TopologicalSpace

noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor

variable {H K H' K' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
  {M' : VonNeumannAlgebra H'} {N' : VonNeumannAlgebra K'}

omit [CompleteSpace H] [CompleteSpace K] in
/-- The Hilbert tensor product of separable spaces is separable. -/
theorem HilbertTensor.separableSpace [SeparableSpace H] [SeparableSpace K] :
    SeparableSpace (HilbertTensor H K) := by
  have hc : Continuous fun p : H × K => tensorVector p.1 p.2 :=
    (tensorCLM (H := H) (K := K)).continuous.comp continuous_fst |>.clm_apply continuous_snd
  have h := ((isSeparable_range hc).span (R := ℂ)).closure
  rw [HilbertTensor.dense_span.closure_eq] at h
  exact isSeparable_univ_iff.1 h

/-- Two isomorphisms give one of the spatial tensor products. -/
theorem NormalStarAlgHom.exists_bijective_tensor (ρ : NormalStarAlgHom M M')
    (hρ : Function.Bijective ρ) (σ : NormalStarAlgHom N N') (hσ : Function.Bijective σ) :
    ∃ Φ : NormalStarAlgHom (spatialTensor M N) (spatialTensor M' N'),
      Function.Bijective Φ.toStarAlgHom ∧ (∀ x, Φ (leftFactor N x) = leftFactor N' (ρ x)) ∧
        ∀ y, Φ (rightFactor M y) = rightFactor M' (σ y) := by
  obtain ⟨ρ', hρ₁, hρ₂⟩ := ρ.exists_inverse hρ
  obtain ⟨σ', hσ₁, hσ₂⟩ := σ.exists_inverse hσ
  obtain ⟨Φ, hΦl, hΦr⟩ := NormalStarAlgHom.exists_tensor ρ σ
  obtain ⟨Ψ, hΨl, hΨr⟩ := NormalStarAlgHom.exists_tensor ρ' σ'
  have hΨΦ : Ψ.comp Φ = .id _ := spatialTensor_hom_ext
    (fun x => (congrArg Ψ (hΦl x)).trans ((hΨl (ρ x)).trans (congrArg (leftFactor N)
      (congrArg (fun f : NormalStarAlgHom M M => f x) hρ₁))))
    (fun y => (congrArg Ψ (hΦr y)).trans ((hΨr (σ y)).trans (congrArg (rightFactor M)
      (congrArg (fun f : NormalStarAlgHom N N => f y) hσ₁))))
  have hΦΨ : Φ.comp Ψ = .id _ := spatialTensor_hom_ext
    (fun x => (congrArg Φ (hΨl x)).trans ((hΦl (ρ' x)).trans (congrArg (leftFactor N')
      (congrArg (fun f : NormalStarAlgHom M' M' => f x) hρ₂))))
    (fun y => (congrArg Φ (hΨr y)).trans ((hΦr (σ' y)).trans (congrArg (rightFactor M')
      (congrArg (fun f : NormalStarAlgHom N' N' => f y) hσ₂))))
  exact ⟨Φ, ⟨Function.LeftInverse.injective (g := Ψ) fun z =>
      congrArg (fun f : NormalStarAlgHom _ _ => f z) hΨΦ,
    Function.RightInverse.surjective (g := Ψ) fun z =>
      congrArg (fun f : NormalStarAlgHom _ _ => f z) hΦΨ⟩, hΦl, hΦr⟩

/-- **The standard form of a spatial tensor product**, for algebras isomorphic to ones on
separable spaces. -/
theorem StandardForm.exists_tensor_of_bijective (S : StandardForm M) (T : StandardForm N)
    [SeparableSpace H'] [SeparableSpace K'] (ρ : NormalStarAlgHom M M') (hρ : Function.Bijective ρ)
    (σ : NormalStarAlgHom N N') (hσ : Function.Bijective σ) :
    ∃ (P : StandardForm (spatialTensor M N))
      (U : P.space ≃ₗᵢ[ℂ] HilbertTensor S.space T.space),
      (∀ x v, U (P.rep (leftFactor N x) v) = leftAmp (S.rep x) (U v)) ∧
      (∀ y v, U (P.rep (rightFactor M y) v) = rightAmp (T.rep y) (U v)) ∧
      (∀ x v, U ((P.right (leftFactor N x)).unop v) = leftAmp (S.right x).unop (U v)) ∧
      ∀ y v, U ((P.right (rightFactor M y)).unop v) = rightAmp (T.right y).unop (U v) := by
  obtain ⟨ρ', hρ₁, hρ₂⟩ := ρ.exists_inverse hρ
  obtain ⟨σ', hσ₁, hσ₂⟩ := σ.exists_inverse hσ
  have hρb : Function.Bijective ρ' := Function.bijective_iff_has_inverse.2
    ⟨ρ, fun y => congrArg (fun f => f y) hρ₂, fun x => congrArg (fun f => f x) hρ₁⟩
  have hσb : Function.Bijective σ' := Function.bijective_iff_has_inverse.2
    ⟨σ, fun y => congrArg (fun f => f y) hσ₂, fun x => congrArg (fun f => f x) hσ₁⟩
  obtain ⟨P, U, hl, hr, hl', hr', -⟩ :=
    (S.pullback ρ' hρb).exists_tensor (T.pullback σ' hσb)
  obtain ⟨Φ, hΦ, hΦl, hΦr⟩ := ρ.exists_bijective_tensor hρ σ hσ
  have e₁ : ∀ x, ρ' (ρ x) = x := fun x => congrArg (fun f => f x) hρ₁
  have e₂ : ∀ y, σ' (σ y) = y := fun y => congrArg (fun f => f y) hσ₁
  refine ⟨P.pullback Φ hΦ, U, fun x v => ?_, fun y v => ?_, fun x v => ?_, fun y v => ?_⟩
  · refine (congrArg (fun z => U (P.rep z v)) (hΦl x)).trans ((hl _ v).trans ?_)
    exact congrArg (fun z => leftAmp (S.rep z) (U v)) (e₁ x)
  · refine (congrArg (fun z => U (P.rep z v)) (hΦr y)).trans ((hr _ v).trans ?_)
    exact congrArg (fun z => rightAmp (T.rep z) (U v)) (e₂ y)
  · refine (congrArg (fun z => U ((P.right z).unop v)) (hΦl x)).trans ((hl' _ v).trans ?_)
    exact congrArg (fun z => leftAmp (S.right z).unop (U v)) (e₁ x)
  · refine (congrArg (fun z => U ((P.right z).unop v)) (hΦr y)).trans ((hr' _ v).trans ?_)
    exact congrArg (fun z => rightAmp (T.right z).unop (U v)) (e₂ y)

end VonNeumannAlgebra
