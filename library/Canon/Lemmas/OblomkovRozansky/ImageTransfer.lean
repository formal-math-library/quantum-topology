/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingSections
import Canon.Lemmas.OblomkovRozansky.ImageInvariants
import Canon.Lemmas.OblomkovRozansky.PushResolution
import Canon.Lemmas.OblomkovRozansky.StabilisationResolution

/-!
# Forms on an image and fixed forms on a fibre product

Let `W` be a stable subset of `𝒳_2` and `F` one of the fibre of a convolution with a crossing,
over `W` where a section is not zero. With the operator `d`, the forms on `W` map by an acyclic map
to those on `F`
fixed by the middle torus, after multiplication by a closed semi-invariant function that generates
the semi-invariant functions of a character of degree at least `-1`. For the trivial character
and the function `1` this is the pullback, as soon as `F` is cut out by functions linear along
the line and the functions on `W` are detected on `F`.

## Main results

* `OblomkovRozansky.isAcyclicMap_imageHom`.
* `OblomkovRozansky.exists_isAcyclicMap_pullback`.
-/

noncomputable section

open Matrix MatrixFactorization TensorProduct
open MatrixFactorization.BorelSpace MatrixFactorization.EquivariantFactorization

namespace OblomkovRozansky

variable {n : ℕ} {j : Fin (n - 1)}
  {F : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point}
  {ρF : ScaledTorus n 3 × ℤˣ →* Module.End ℂ ℂ} {c : Fin n → ℤ}
  (hρF : ∀ t, ρF ((MonoidHom.inl (ScaledTorus n 3) ℤˣ).comp (copyTorusHom n (1 : Fin 3)) t) 1 =
    (borelCharacter c (borelDiag t) : ℂ))
  {σ : (configurationSpace n 3).leftInvariants}
  (hsemi : ∀ b, ∀ z ∈ F, σ.1 (middleBorel b • z) = (borelCharacter c b : ℂ) * σ.1 z)
  {W : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
  {ψ : ScaledTorus n 2 × ℤˣ →* Module.End ℂ ℂ}

/-- The torus and the parity on the section, when they are given on its values. -/
theorem locusInvariantsAction_sectionForm
    (hweight : ∀ (s : ScaledTorus n 2) (u : ℤˣ), ∀ z ∈ F,
      ρF (extendTorus n (proj13 n).copy s, u) 1 *
          σ.1 ((torusIncl (GL (Fin n) ℂ) n 3 (extendTorus n (proj13 n).copy s))⁻¹ • z) =
        ψ (s, u) 1 * σ.1 z)
    (s : ScaledTorus n 2 × ℤˣ) :
    (proj13 n).locusInvariantsAction F ρF s (sectionForm hρF hsemi) =
      ψ s 1 • sectionForm hρF hsemi := by
  obtain ⟨s, u⟩ := s
  refine Subtype.ext (ext_locusEval fun T z => ?_)
  show (configurationSpace n 3).locusEval F ℂ ((configurationSpace n 3).locusAction F ρF
      (extendTorus n (proj13 n).copy s, u) (ScalarForms.ofFunction (Root n 3) (configurationSpace n 3).leftInvariants σ • locusOne F)) T z =
    (configurationSpace n 3).locusEval F ℂ
      (ψ (s, u) 1 • ScalarForms.ofFunction (Root n 3) (configurationSpace n 3).leftInvariants σ • locusOne F) T z
  rw [locusAction_smul, locusAction_locusOne, smul_comm, map_smul, Pi.smul_apply,
    Pi.smul_apply, locusEval_smul_locusOne, map_smul, Pi.smul_apply, Pi.smul_apply,
    locusEval_smul_locusOne]
  have hu : (configurationSpace n 3).invariantAction (extendTorus n (proj13 n).copy s, u)
        (ScalarForms.ofFunction (Root n 3) (configurationSpace n 3).leftInvariants σ) =
      (configurationSpace n 3).invariantTorusAction (extendTorus n (proj13 n).copy s)
        (ScalarForms.ofFunction (Root n 3) (configurationSpace n 3).leftInvariants σ) := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [invariantAction_one_right]
    · rw [invariantAction_neg_one, ScalarForms.parity_ofFunction]
  rw [hu, coeff_invariantTorusAction, formsAction_apply, Pi.smul_apply, BorelSpace.mapRep_apply,
    MonoidHom.one_apply, Module.End.one_apply, ScalarForms.coeff_ofFunction]
  by_cases hT : T = ∅
  · subst hT
    rw [Forms.single_apply_self, monomialWeight, Finset.prod_empty, MonoidHom.one_apply,
      Units.val_one, one_smul]
    exact hweight s u z.1 z.2
  · simp [Forms.single_apply_ne hT]

variable (hmaps : ∀ z ∈ F, σ.1 z ≠ 0 → (proj13 n).toMorphism.toFun z ∈ W)

include hρF hsemi in
/-- The operator `d` kills a closed section. -/
theorem fixedEnd_sectionForm
    (hfix : ∀ (r : Root n 3) (t : ℂ), ∀ z ∈ F,
      σ.1 ((rootSubgroup (G := GL (Fin n) ℂ) r t)⁻¹ • z) = σ.1 z) :
    (proj13 n).fixedEnd (intertwinesUpTo_locusOperator_zero ρF) (sectionForm hρF hsemi) =
      imageHom hρF hsemi hmaps ((configurationSpace n 2).locusOperator W 0
        ((configurationSpace n 2).toLocus W ℂ
          ((1 : (configurationSpace n 2).InvariantForms) ⊗ₜ 1))) := by
  refine Subtype.ext ?_
  rw [Projection.coe_fixedEnd, locusOperator_one_tmul, LinearMap.zero_apply, map_zero, map_zero]
  show (configurationSpace n 3).locusOperator F 0 (ScalarForms.ofFunction (Root n 3) (configurationSpace n 3).leftInvariants σ • locusOne F) = 0
  rw [locusOperator_smul, invariantCe_ofFunction_smul_eq_zero σ hfix, locusOperator_one_tmul,
    LinearMap.zero_apply, map_zero, smul_zero, add_zero]

include hρF hsemi in
/-- **The forms on the image map acyclically to the fixed forms on the fibre product.** -/
theorem isAcyclicMap_imageHom [Fact ((configurationSpace n 3).IsClosedLocus F)]
    (hF : F ≤ fibreAmbient j) (hW : ∀ w ∈ W, potential n w = 0)
    (hFW : ∀ z ∈ F, potential n ((proj13 n).toMorphism.toFun z) = 0)
    (hweight : ∀ (s : ScaledTorus n 2) (u : ℤˣ), ∀ z ∈ F,
      ρF (extendTorus n (proj13 n).copy s, u) 1 *
          σ.1 ((torusIncl (GL (Fin n) ℂ) n 3 (extendTorus n (proj13 n).copy s))⁻¹ • z) =
        ψ (s, u) 1 * σ.1 z)
    (hfix : ∀ (r : Root n 3) (t : ℂ), ∀ z ∈ F,
      σ.1 ((rootSubgroup (G := GL (Fin n) ℂ) r t)⁻¹ • z) = σ.1 z)
    (hc : -1 ≤ twistDegree j c)
    (hsurj : ∀ G ∈ (configurationSpace n 3).leftInvariants,
      (∀ b, ∀ z ∈ F, G (middleBorel b • z) = (borelCharacter c b : ℂ) * G z) →
      ∃ a ∈ (configurationSpace n 2).leftInvariants,
        ∀ z ∈ F, G z = a ((proj13 n).toMorphism.toFun z) * σ.1 z)
    (hinj : ∀ a ∈ (configurationSpace n 2).leftInvariants,
      (∀ z ∈ F, a ((proj13 n).toMorphism.toFun z) * σ.1 z = 0) → ∀ w ∈ W, a w = 0) :
    IsAcyclicMap (potential n) ((configurationSpace n 2).locusAction W ψ)
      ((proj13 n).locusInvariantsAction F ρF) ((configurationSpace n 2).locusOperator W 0)
      ((proj13 n).fixedEnd (intertwinesUpTo_locusOperator_zero ρF))
      (imageHom hρF hsemi hmaps) := by
  have hP := potential_mem_leftInvariants n
  have hact := locusInvariantsAction_sectionForm hρF hsemi hweight
  have hcomm := fixedEnd_sectionForm hρF hsemi hmaps hfix
  have hNF : IsSemilinearFactor ScalarForms.parity (configurationSpace n 3).invariantCe
      ((proj13 n).toMorphism.invariantComap (invariantPotential hP))
      ((configurationSpace n 3).locusOperator F (0 : ℂ →ₗ[ℂ] _)) := by
    rw [(proj13 n).toMorphism.invariantComap_invariantPotential hP]
    exact isSemilinearFactor_locusOperator_zero _ hFW
  have hNI := isSemilinearFactor_locusOperator_zero (W := ℂ) hP hW
  refine ⟨isModuleHom_imageHom hρF hsemi hmaps hact _ hNF hNI hcomm, fun Q hQ => ?_⟩
  exact isTotallyAcyclicFrom_imageHom hρF hF hsemi hmaps hact _ hNF
    (intertwinesUpTo_locusOperator_zero ψ) hNI hcomm
    (fun T z _ => by
      rw [locusOperator_one_tmul, LinearMap.zero_apply, map_zero, map_zero]
      rfl)
    hc hsurj hinj (parity_invariantPotential hP) Q.iSup_weightVectors_generatorAction
    (intertwinesUpTo_freeTotal hQ) (isSemilinearFactor_freeTotal hQ hP)

variable {ι : Type*} [Fintype ι] {g : ι → (configurationSpace n 3).Point → ℂ}
  {α β : ι → (configurationSpace n 2).leftInvariants}

/-- **Pullback to the fibre product is an acyclic map from the forms on the image**, when the
functions on the image are detected on the fibre product and this is cut out by functions linear
along the line. -/
theorem exists_isAcyclicMap_pullback [Fact ((configurationSpace n 3).IsClosedLocus F)]
    (hmaps : ∀ z ∈ F, (proj13 n).toMorphism.toFun z ∈ W)
    (hF : F ≤ fibreAmbient j)
    (hW : ∀ w ∈ W, potential n w = 0)
    (hdetect : ∀ a ∈ (configurationSpace n 2).leftInvariants,
      (∀ z ∈ F, a ((proj13 n).toMorphism.toFun z) = 0) → ∀ w ∈ W, a w = 0)
    (hgen : ∀ G ∈ (configurationSpace n 3).leftInvariants, (∀ z ∈ F, G z = 0) →
      ∃ co : ι → (configurationSpace n 3).leftInvariants,
        ∀ z ∈ fibreAmbient j, G z = ∑ i, (co i).1 z * g i z)
    (hzero : ∀ i, ∀ z ∈ F, g i z = 0)
    (hlin : ∀ i w x, g i (chartPoint j 0 w x) = (α i).1 w + x * (β i).1 w)
    (hlin₁ : ∀ i w y, chartPoint j 1 w y ∈ F → (β i).1 w + y * (α i).1 w = 0) :
    ∃ f, IsAcyclicMap (potential n) ((configurationSpace n 2).locusAction W ψ)
      ((proj13 n).locusInvariantsAction F
        (ψ.comp ((restrictTorus n (proj13 n).toMorphism.copies).prodMap (MonoidHom.id ℤˣ))))
      ((configurationSpace n 2).locusOperator W 0)
      ((proj13 n).fixedEnd (intertwinesUpTo_locusOperator_zero
        (ψ.comp ((restrictTorus n (proj13 n).toMorphism.copies).prodMap (MonoidHom.id ℤˣ))))) f := by
  set ρ := ψ.comp ((restrictTorus n (proj13 n).toMorphism.copies).prodMap (MonoidHom.id ℤˣ))
  have hmiddle : ∀ t, ρ ((MonoidHom.inl (ScaledTorus n 3) ℤˣ).comp
      (copyTorusHom n (1 : Fin 3)) t) 1 = (borelCharacter (0 : Fin n → ℤ) (borelDiag t) : ℂ) := by
    intro t
    have h : restrictTorus n (proj13 n).toMorphism.copies (copyTorusHom n (1 : Fin 3) t) = 1 :=
      Prod.ext (funext fun k => Pi.mulSingle_eq_of_ne (Fin.succAbove_ne 1 k) _) rfl
    rw [borelCharacter_apply]
    simp only [Pi.zero_apply, _root_.zpow_zero, Finset.prod_const_one]
    show ψ (restrictTorus n (proj13 n).toMorphism.copies (copyTorusHom n (1 : Fin 3) t), 1) 1 = 1
    rw [h]
    simp [Prod.mk_one_one]
  have hext : ∀ s : ScaledTorus n 2,
      restrictTorus n (proj13 n).toMorphism.copies (extendTorus n (proj13 n).copy s) = s :=
    fun s => Prod.ext (funext fun i =>
      Fin.insertNth_apply_succAbove (α := fun _ => Fin n → ℂˣ) (1 : Fin 3) 1 s.1 i) rfl
  have hone : ∀ b, ((borelCharacter (0 : Fin n → ℤ) b : ℂˣ) : ℂ) = 1 := fun b => by
    simp [borelCharacter_apply]
  refine ⟨_, isAcyclicMap_imageHom (σ := 1) hmiddle (fun b z _ => by rw [hone]; simp)
    (fun z hz _ => hmaps z hz) hF hW (fun z hz => hW _ (hmaps z hz))
    (fun s u z _ => ?_) (fun _ _ _ _ => rfl) (by simp [twistDegree]) (fun G hG hsemi => ?_)
    fun a ha h => hdetect a ha fun z hz => by simpa using h z hz⟩
  · show ψ (restrictTorus n (proj13 n).toMorphism.copies (extendTorus n (proj13 n).copy s), u) 1 *
      _ = _
    rw [hext]
    rfl
  · obtain ⟨a, ha, h⟩ := exists_eq_comp_proj13 hF 0 (by simp [twistDegree]) hgen hzero hlin hlin₁
      hG hsemi
    refine ⟨a, ha, fun z hz => ?_⟩
    obtain ⟨e, he⟩ : ∃ e, chartScalar j e z ≠ 0 :=
      (exists_chartScalar_ne_zero (hF hz)).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
    rw [h e z hz he, hone]
    simp

end OblomkovRozansky
