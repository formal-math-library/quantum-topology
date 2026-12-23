/-
The signature is carried along maps that are bijective on classes and cover each simplex once.
-/
import Canon.Lemmas.Inertia.CommonPullback
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.CupForm

/-!
# Transfer of the signature

A map of an oriented complex with boundary to another that is bijective on relative classes and
covers each 4-simplex once carries the signature over.

## Main results

* `SimplicialCochain.intersectionForm_eq_of_sub_mem`: the form is one of classes.
* `SimplicialCochain.signature_eq_of_pullback`: the transfer.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex

namespace SimplicialCochain

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] [AddCommGroup F]
  [Module ℝ F] [DecidableEq F] {K : SimplicialComplex ℝ E} {W : SimplicialComplex ℝ F}

/-- The cochains of a finite complex form a finite-dimensional space. -/
theorem finiteDimensional_relativeTwoCocycles (hK : K.faces.Finite) :
    FiniteDimensional ℝ K.relativeTwoCocycles := by
  have : Finite {v : Fin 3 → E | K.IsOrderedFace v} := (finite_listings hK 2).to_subtype
  refine Module.Finite.of_injective
    ((LinearMap.funLeft ℝ ℝ (Subtype.val : {v : Fin 3 → E | K.IsOrderedFace v} → _)).comp
      K.relativeTwoCocycles.subtype) fun φ χ h => Subtype.ext (funext fun v => ?_)
  by_cases hv : K.IsOrderedFace v
  · exact congrFun h ⟨v, hv⟩
  · rw [φ.2.1 v hv, χ.2.1 v hv]

/-- The form takes one value on a class. -/
theorem intersectionForm_eq_of_sub_mem (hK : K.faces.Finite) (ω : K.Orientation 4)
    (φ χ : K.relativeTwoCocycles) (h : φ.1 - χ.1 ∈ coboundaries K (K.boundary 4) 1) :
    ω.intersectionForm φ = ω.intersectionForm χ := by
  have hmem : ∀ ψ : K.relativeTwoCocycles, ψ.1 ∈ cocycles K (K.boundary 4) 2 := fun ψ =>
    relativeTwoCocycles_eq K ▸ ψ.2
  rw [intersectionForm_eq_cupSum hK, intersectionForm_eq_cupSum hK]
  have e : φ.1 = (φ.1 - χ.1) + χ.1 := (sub_add_cancel _ _).symm
  conv_lhs => rw [e]
  have hd : φ.1 - χ.1 ∈ cocycles K (K.boundary 4) 2 := sub_mem (hmem φ) (hmem χ)
  rw [cupSum_add_left, cupSum_add_right, cupSum_add_right, cupSum_coboundary hK ω h hd,
    cupSum_coboundary hK ω h (hmem χ), cupSum_comm hK ω (hmem χ).1.1 hd.1.1,
    cupSum_coboundary hK ω h (hmem χ)]
  simp

/-- **Transfer.** A map of pairs that is bijective on classes and covers each 4-simplex once
carries the signature over. -/
theorem signature_eq_of_pullback (hK : K.faces.Finite) (hW : W.faces.Finite)
    (ω : K.Orientation 4) (oW : W.Orientation 4) {f : E → F}
    (hf : IsPairMap K (K.boundary 4) W (W.boundary 4) f)
    (hbij : Function.Bijective (hf.map 1))
    (hdeg : ∀ w, W.IsOrderedFace w →
      ∑ v ∈ (listings 4 hK).filter (fun v => f ∘ v = w), ω.toFun v = oW.toFun w) :
    ω.signature = oW.signature := by
  have := finiteDimensional_relativeTwoCocycles hK
  have := finiteDimensional_relativeTwoCocycles hW
  let D : Submodule ℝ K.relativeTwoCocycles :=
    (coboundaries K (K.boundary 4) 1).comap K.relativeTwoCocycles.subtype
  have hpull : ∀ φ ∈ W.relativeTwoCocycles, pullback K f 2 φ ∈ K.relativeTwoCocycles :=
    fun φ hφ => by
      rw [relativeTwoCocycles_eq] at hφ ⊢
      exact hf.pullback_mem_cocycles hφ
  let P : W.relativeTwoCocycles →ₗ[ℝ] K.relativeTwoCocycles := (pullback K f 2).restrict hpull
  let p₁ : W.relativeTwoCocycles × D →ₗ[ℝ] W.relativeTwoCocycles := LinearMap.fst ℝ _ _
  let p₂ : W.relativeTwoCocycles × D →ₗ[ℝ] K.relativeTwoCocycles := P.coprod D.subtype
  have h₁ : Function.Surjective p₁ := Prod.fst_surjective
  have h₂ : Function.Surjective p₂ := fun χ => by
    obtain ⟨c, hc⟩ := hbij.2 (Submodule.Quotient.mk ⟨χ.1, relativeTwoCocycles_eq K ▸ χ.2⟩)
    induction c using Submodule.Quotient.induction_on with | _ φ => ?_
    rw [hf.map_mk, eq_comm, mk_eq_mk] at hc
    let φ' : W.relativeTwoCocycles := ⟨φ.1, (relativeTwoCocycles_eq W).symm ▸ φ.2⟩
    exact ⟨(φ', ⟨χ - P φ', hc⟩), by simp [p₂]⟩
  have heq : oW.intersectionForm.comp p₁ = ω.intersectionForm.comp p₂ := by
    refine QuadraticMap.ext fun ⟨φ, d⟩ => ?_
    show oW.intersectionForm φ = ω.intersectionForm (P φ + d.1)
    rw [intersectionForm_eq_of_sub_mem hK ω (P φ + d.1) (P φ) (by
        rw [Submodule.coe_add, add_sub_cancel_left]; exact d.2),
      intersectionForm_eq_cupSum hK, intersectionForm_eq_cupSum hW]
    congr 1
    exact (cupSum_pullback hK hW ω oW hf.1 hdeg _ _).symm
  show (sigPos ω.intersectionForm : ℤ) - sigNeg ω.intersectionForm =
    (sigPos oW.intersectionForm : ℤ) - sigNeg oW.intersectionForm
  let qK : QuadraticForm ℝ K.relativeTwoCocycles := ω.intersectionForm
  let qW : QuadraticForm ℝ W.relativeTwoCocycles := oW.intersectionForm
  have hc : qK.comp p₂ = qW.comp p₁ := heq.symm
  have e1 := @QuadraticForm.sigPos_eq_of_comp_eq ℝ (W.relativeTwoCocycles × D)
    K.relativeTwoCocycles W.relativeTwoCocycles _ _ _ _ _ _ _ _ _ _ qK qW p₂ p₁ h₂ h₁ hc
  have e2 := @QuadraticForm.sigNeg_eq_of_comp_eq ℝ (W.relativeTwoCocycles × D)
    K.relativeTwoCocycles W.relativeTwoCocycles _ _ _ _ _ _ _ _ _ _ qK qW p₂ p₁ h₂ h₁ hc
  show (sigPos qK : ℤ) - sigNeg qK = (sigPos qW : ℤ) - sigNeg qW
  rw [e1, e2]

end SimplicialCochain
