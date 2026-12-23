/-
Associativity of the spatial tensor product.
-/
import Canon.Lemmas.VonNeumann.SpatialTensor.Element
import Canon.Lemmas.VonNeumann.SpatialTensor.Oriented
import Canon.Lemmas.VonNeumann.SpatialTensor.Unit

/-!
# Associativity of the spatial tensor product

The unitary that moves the brackets of three Hilbert spaces carries `(M ⊗̄ N) ⊗̄ R` onto
`M ⊗̄ (N ⊗̄ R)`, and tensor products of normal isomorphisms are isomorphisms.

## Main results

* `VonNeumannAlgebra.HilbertTensor.exists_assoc`: the unitary.
* `VonNeumannAlgebra.exists_spatialTensor_assoc`: the isomorphism of algebras.
* `VonNeumannAlgebra.exists_reassociate`: reassociation of given products.
* `VonNeumannAlgebra.NormalStarAlgHom.exists_tensor_bijective`: tensor products of isomorphisms.
-/

universe u

open TomitaTakesaki
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor

variable {H K L H' K' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

variable (H K L) in
omit [CompleteSpace L] in
/-- **The unitary that moves the brackets.** -/
theorem HilbertTensor.exists_assoc :
    ∃ e : HilbertTensor (HilbertTensor H K) L ≃ₗᵢ[ℂ] HilbertTensor H (HilbertTensor K L),
      ∀ x y z, e (tensorVector (tensorVector x y) z) = tensorVector x (tensorVector y z) := by
  let ι : L → (K →L[ℂ] HilbertTensor K L) := fun z => (tensorCLM (H := K) (K := L)).flip z
  have hι : ∀ (z : L) (y : K), ι z y = tensorVector y z := fun z y => rfl
  have hadd : ∀ z z' : L, ι (z + z') = ι z + ι z' := fun z z' => map_add _ z z'
  have hsmul : ∀ (c : ℂ) (z : L), ι (c • z) = c • ι z := fun c z => map_smul _ c z
  have hinner : ∀ z z' : L,
      ContinuousLinearMap.adjoint (ι z) ∘L ι z' = ⟪z, z'⟫_ℂ • (1 : K →L[ℂ] K) := by
    intro z z'
    refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun w => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hι, hι]
    simp [inner_smul_right, mul_comm]
  let f : HilbertTensor H K →ₗ[ℂ] L →ₗ[ℂ] HilbertTensor H (HilbertTensor K L) :=
    LinearMap.mk₂ ℂ (fun w z => map (1 : H →L[ℂ] H) (ι z) w)
      (fun w w' z => map_add _ w w') (fun c w z => map_smul _ c w)
      (fun w z z' => by simp [hadd, map_add_right])
      (fun c w z => by simp [hsmul, map_smul_right])
  have hf : ∀ w w' z z', ⟪f w z, f w' z'⟫_ℂ = ⟪w, w'⟫_ℂ * ⟪z, z'⟫_ℂ := by
    intro w w' z z'
    show ⟪map (1 : H →L[ℂ] H) (ι z) w, map (1 : H →L[ℂ] H) (ι z') w'⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, adjoint_map,
      ← HilbertTensor.map_comp, hinner,
      show ContinuousLinearMap.adjoint (1 : H →L[ℂ] H) ∘L 1 = 1 by
        rw [← ContinuousLinearMap.star_eq_adjoint, star_one]; rfl,
      map_smul_right, HilbertTensor.map_one]
    simp [inner_smul_right, mul_comm]
  have hd : Dense (Submodule.span ℂ (Set.range fun p : HilbertTensor H K × L => f p.1 p.2) :
      Set (HilbertTensor H (HilbertTensor K L))) := by
    refine (dense_span_of_dense (s := (Set.univ : Set H))
      (t := Set.range fun p : K × L => tensorVector p.1 p.2)
      ((dense_univ).mono Submodule.subset_span) dense_span).mono (Submodule.span_mono ?_)
    rintro _ ⟨x, -, _, ⟨⟨y, z⟩, rfl⟩, rfl⟩
    exact ⟨(tensorVector x y, z), (map_tensorVector _ _ x y).trans rfl⟩
  obtain ⟨e, he⟩ := HilbertTensor.exists_isometryEquiv f hf hd
  exact ⟨e, fun x y z => (he _ z).trans ((map_tensorVector _ _ x y).trans rfl)⟩

variable {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {R : VonNeumannAlgebra L}
  {M' : VonNeumannAlgebra H'} {N' : VonNeumannAlgebra K'}

/-- If the generators of `M ⊗̄ N`, amplified on the left, lie in `Q`, so does all of it. -/
theorem leftAmp_mem_of_factors {Q : VonNeumannAlgebra (HilbertTensor (HilbertTensor H K) L)}
    (hl : ∀ x ∈ M, leftAmp (leftAmp x) ∈ Q) (hr : ∀ y ∈ N, leftAmp (rightAmp y) ∈ Q)
    {w : HilbertTensor H K →L[ℂ] HilbertTensor H K} (hw : w ∈ spatialTensor M N) :
    leftAmp w ∈ Q := by
  refine IsNormalMap.apply_mem_of_generators (M := spatialTensor M N)
    (S := tensorGenerators M N) le_rfl (leftAmpHom (spatialTensor M N) L)
    (isNormalMap_leftAmp _) Q ?_ ⟨w, hw⟩
  rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
  · exact ⟨leftFactor N ⟨x, hx⟩, rfl, hl x hx⟩
  · exact ⟨rightFactor M ⟨y, hy⟩, rfl, hr y hy⟩

/-- If the generators of `N ⊗̄ R`, amplified on the right, lie in `Q`, so does all of it. -/
theorem rightAmp_mem_of_factors {Q : VonNeumannAlgebra (HilbertTensor H (HilbertTensor K L))}
    (hl : ∀ y ∈ N, rightAmp (leftAmp y) ∈ Q) (hr : ∀ z ∈ R, rightAmp (rightAmp z) ∈ Q)
    {w : HilbertTensor K L →L[ℂ] HilbertTensor K L} (hw : w ∈ spatialTensor N R) :
    rightAmp w ∈ Q := by
  refine IsNormalMap.apply_mem_of_generators (M := spatialTensor N R)
    (S := tensorGenerators N R) le_rfl (rightAmpHom H (spatialTensor N R))
    (isNormalMap_rightAmp _) Q ?_ ⟨w, hw⟩
  rintro _ (⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩)
  · exact ⟨leftFactor R ⟨y, hy⟩, rfl, hl y hy⟩
  · exact ⟨rightFactor N ⟨z, hz⟩, rfl, hr z hz⟩

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace L] in
/-- Operators that agree on tensors of three vectors are equal, after the brackets are moved. -/
private theorem conj_eq_of_apply_tensorVector
    {e : HilbertTensor (HilbertTensor H K) L ≃ₗᵢ[ℂ] HilbertTensor H (HilbertTensor K L)}
    (he : ∀ x y z, e (tensorVector (tensorVector x y) z) = tensorVector x (tensorVector y z))
    {T : HilbertTensor (HilbertTensor H K) L →L[ℂ] HilbertTensor (HilbertTensor H K) L}
    {T' : HilbertTensor H (HilbertTensor K L) →L[ℂ] HilbertTensor H (HilbertTensor K L)}
    (h : ∀ x y z, e (T (tensorVector (tensorVector x y) z)) =
      T' (tensorVector x (tensorVector y z))) : e.conjStarAlgEquiv T = T' := by
  refine HilbertTensor.ext fun x w => ?_
  refine congrFun (congrArg DFunLike.coe (HilbertTensor.ext
    (f := e.conjStarAlgEquiv T ∘L tensorCLM x) (g := T' ∘L tensorCLM x) fun y z => ?_)) w
  show e (T (e.symm (tensorVector x (tensorVector y z)))) = T' (tensorVector x (tensorVector y z))
  rw [← h, ← he, e.symm_apply_apply]

variable (M N R) in
/-- The unitary that moves the brackets carries the one triple product onto the other. -/
private theorem exists_conj_assoc :
    ∃ e : HilbertTensor (HilbertTensor H K) L ≃ₗᵢ[ℂ] HilbertTensor H (HilbertTensor K L),
      (∀ T, e.conjStarAlgEquiv T ∈ spatialTensor M (spatialTensor N R) ↔
        T ∈ spatialTensor (spatialTensor M N) R) ∧
      (∀ x, e.conjStarAlgEquiv (leftAmp (leftAmp x)) = leftAmp x) ∧
      (∀ y, e.conjStarAlgEquiv (leftAmp (rightAmp y)) = rightAmp (leftAmp y)) ∧
      ∀ z, e.conjStarAlgEquiv (rightAmp z) = rightAmp (rightAmp z) := by
  obtain ⟨e, he⟩ := HilbertTensor.exists_assoc H K L
  have hl : ∀ x : H →L[ℂ] H, e.conjStarAlgEquiv (leftAmp (leftAmp x)) = leftAmp x :=
    fun a => conj_eq_of_apply_tensorVector he fun x y z => by simp [he]
  have hm : ∀ y : K →L[ℂ] K, e.conjStarAlgEquiv (leftAmp (rightAmp y)) = rightAmp (leftAmp y) :=
    fun a => conj_eq_of_apply_tensorVector he fun x y z => by simp [he]
  have hr : ∀ z : L →L[ℂ] L, e.conjStarAlgEquiv (rightAmp z) = rightAmp (rightAmp z) :=
    fun a => conj_eq_of_apply_tensorVector he fun x y z => by simp [he]
  refine ⟨e, ?_, hl, hm, hr⟩
  obtain ⟨Q, hQ⟩ := exists_map_conj e (spatialTensor (spatialTensor M N) R)
  have hQ' := conj_mem_iff_of_coe_eq hQ
  obtain ⟨P, hP⟩ := exists_map_conj e.symm (spatialTensor M (spatialTensor N R))
  have hP' : ∀ T, T ∈ P ↔ e.conjStarAlgEquiv T ∈ spatialTensor M (spatialTensor N R) := fun T => by
    rw [← conj_mem_iff_of_coe_eq hP, ← e.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply]
  refine fun T => ⟨fun hT => (hQ' T).1 ?_, fun hT => (hP' T).1 ?_⟩
  · refine generated_le (M := Q) ?_ hT
    rintro _ (⟨x, hx, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact hl x ▸ (hQ' _).2 (leftAmp_mem_spatialTensor (leftAmp_mem_spatialTensor hx))
    · exact rightAmp_mem_of_factors
        (fun y hy => hm y ▸ (hQ' _).2 (leftAmp_mem_spatialTensor (rightAmp_mem_spatialTensor hy)))
        (fun z hz => hr z ▸ (hQ' _).2 (rightAmp_mem_spatialTensor hz)) hw
  · refine generated_le (M := P) ?_ hT
    rintro _ (⟨w, hw, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact leftAmp_mem_of_factors
        (fun x hx => (hP' _).2 ((hl x).symm ▸ leftAmp_mem_spatialTensor hx))
        (fun y hy => (hP' _).2 ((hm y).symm ▸ rightAmp_mem_spatialTensor
          (leftAmp_mem_spatialTensor hy))) hw
    · exact (hP' _).2 ((hr z).symm ▸ rightAmp_mem_spatialTensor (rightAmp_mem_spatialTensor hz))

/-- What moving the brackets does to the three factors. -/
def MovesBrackets (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) (R : VonNeumannAlgebra L)
    (Φ : NormalStarAlgHom (spatialTensor (spatialTensor M N) R)
      (spatialTensor M (spatialTensor N R))) : Prop :=
  Function.Bijective Φ.onElement ∧
    (∀ x, Φ.onElement (leftElement R (leftElement N x)) = leftElement (spatialTensor N R) x) ∧
    (∀ y, Φ.onElement (leftElement R (rightElement M y)) = rightElement M (leftElement R y)) ∧
    ∀ z, Φ.onElement (rightElement (spatialTensor M N) z) = rightElement M (rightElement N z)

variable (M N R) in
/-- The brackets of three factors can be moved. -/
theorem exists_movesBrackets : ∃ Φ, MovesBrackets M N R Φ := by
  obtain ⟨e, h, hl, hm, hr⟩ := exists_conj_assoc M N R
  obtain ⟨Φ, hb, hΦ⟩ := exists_onElement_conj e h
  exact ⟨Φ, hb, fun x => Element.ext ((hΦ _).trans (hl x.val)),
    fun y => Element.ext ((hΦ _).trans (hm y.val)), fun z => Element.ext ((hΦ _).trans (hr z.val))⟩

variable (M N R) in
/-- **Associativity of the spatial tensor product.** -/
theorem exists_spatialTensor_assoc :
    ∃ Φ : NormalStarAlgHom (spatialTensor (spatialTensor M N) R)
        (spatialTensor M (spatialTensor N R)), Function.Bijective Φ.toStarAlgHom ∧
      (∀ x, Φ (leftFactor R (leftFactor N x)) = leftFactor (spatialTensor N R) x) ∧
      (∀ y, Φ (leftFactor R (rightFactor M y)) = rightFactor M (leftFactor R y)) ∧
      ∀ z, Φ (rightFactor (spatialTensor M N) z) = rightFactor M (rightFactor N z) :=
  exists_movesBrackets M N R

/-- **Tensor products of isomorphisms are isomorphisms.** -/
theorem NormalStarAlgHom.exists_tensor_bijective (ρ : NormalStarAlgHom M M')
    (σ : NormalStarAlgHom N N') (hρ : Function.Bijective ρ.toStarAlgHom)
    (hσ : Function.Bijective σ.toStarAlgHom) :
    ∃ Φ : NormalStarAlgHom (spatialTensor M N) (spatialTensor M' N'),
      Function.Bijective Φ.toStarAlgHom ∧
        (∀ x, Φ (leftFactor N x) = leftFactor N' (ρ x)) ∧
          ∀ y, Φ (rightFactor M y) = rightFactor M' (σ y) :=
  exists_bijective_isTensorHom ρ σ hρ hσ

section Reassociate

variable {V W X : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {T : VonNeumannAlgebra V}
  {U : VonNeumannAlgebra W} {P : VonNeumannAlgebra X}

private theorem exists_onElement_reassociate (τ : NormalStarAlgHom T (spatialTensor M N))
    (hτ : Function.Bijective τ.onElement) (σ : NormalStarAlgHom U (spatialTensor N R))
    (hσ : Function.Bijective σ.onElement) (π : NormalStarAlgHom P (spatialTensor T R))
    (hπ : Function.Bijective π.onElement) :
    ∃ e : NormalStarAlgHom P (spatialTensor M U), Function.Bijective e.onElement ∧
      (∀ x a p, τ.onElement a = leftElement N x → π.onElement p = leftElement R a →
        e.onElement p = leftElement U x) ∧
      (∀ y a p b, τ.onElement a = rightElement M y → π.onElement p = leftElement R a →
        σ.onElement b = leftElement R y → e.onElement p = rightElement M b) ∧
      ∀ z p b, π.onElement p = rightElement T z → σ.onElement b = rightElement N z →
        e.onElement p = rightElement M b := by
  obtain ⟨σ', hσ', hσ''⟩ := σ.exists_onElement_inverse hσ
  obtain ⟨F, hF, hFl, hFr⟩ := exists_bijective_isTensorHom τ (.id R) hτ
    NormalStarAlgHom.bijective_onElement_id
  obtain ⟨Θ, hΘ, hΘl, hΘm, hΘr⟩ := exists_movesBrackets M N R
  obtain ⟨G, hG, hGl, hGr⟩ := exists_bijective_isTensorHom (.id M) σ'
    NormalStarAlgHom.bijective_onElement_id ⟨Function.LeftInverse.injective fun _ => hσ'' _ _ rfl,
      Function.RightInverse.surjective fun _ => hσ' _ _ rfl⟩
  refine ⟨G.comp (Θ.comp (F.comp π)), NormalStarAlgHom.bijective_onElement_comp hG
      (NormalStarAlgHom.bijective_onElement_comp hΘ
        (NormalStarAlgHom.bijective_onElement_comp hF hπ)),
    fun x a p ha hp => ?_, fun y a p b ha hp hb => ?_, fun z p b hp hb => ?_⟩
  · exact NormalStarAlgHom.onElement_comp (NormalStarAlgHom.onElement_comp
      (NormalStarAlgHom.onElement_comp hp ((hFl a).trans (congrArg (leftElement R) ha)))
      (hΘl x)) ((hGl x).trans (congrArg (leftElement U) (NormalStarAlgHom.onElement_id x)))
  · exact NormalStarAlgHom.onElement_comp (NormalStarAlgHom.onElement_comp
      (NormalStarAlgHom.onElement_comp hp ((hFl a).trans (congrArg (leftElement R) ha)))
      (hΘm y)) ((hGr _).trans (congrArg (rightElement M) (hσ' _ _ hb)))
  · exact NormalStarAlgHom.onElement_comp (NormalStarAlgHom.onElement_comp
      (NormalStarAlgHom.onElement_comp hp ((hFr z).trans
        (congrArg (rightElement (spatialTensor M N)) (NormalStarAlgHom.onElement_id z))))
        (hΘr z))
      ((hGr _).trans (congrArg (rightElement M) (hσ' _ _ hb)))

/-- **A product of a product can be reassociated**: isomorphisms `P ≅ T ⊗̄ R`, `T ≅ M ⊗̄ N` and
`U ≅ N ⊗̄ R` give one `P ≅ M ⊗̄ U` that agrees with them on each of the three factors. -/
theorem exists_reassociate (τ : NormalStarAlgHom T (spatialTensor M N))
    (hτ : Function.Bijective τ.toStarAlgHom) (σ : NormalStarAlgHom U (spatialTensor N R))
    (hσ : Function.Bijective σ.toStarAlgHom) (π : NormalStarAlgHom P (spatialTensor T R))
    (hπ : Function.Bijective π.toStarAlgHom) :
    ∃ e : NormalStarAlgHom P (spatialTensor M U), Function.Bijective e.toStarAlgHom ∧
      (∀ x a p, τ a = leftFactor N x → π p = leftFactor R a → e p = leftFactor U x) ∧
      (∀ y a p b, τ a = rightFactor M y → π p = leftFactor R a → σ b = leftFactor R y →
        e p = rightFactor M b) ∧
      ∀ z p b, π p = rightFactor T z → σ b = rightFactor N z → e p = rightFactor M b :=
  exists_onElement_reassociate τ hτ σ hσ π hπ

end Reassociate

end VonNeumannAlgebra
