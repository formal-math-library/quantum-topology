/-
Tensor products of injective homomorphisms and of antihomomorphisms.
-/
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal
import Canon.Lemmas.VonNeumann.Transpose

/-!
# Tensor products of normal antihomomorphisms

The tensor product of injective normal homomorphisms is injective. Normal antihomomorphisms have
tensor products too: transposed, they are homomorphisms.

## Main results

* `VonNeumannAlgebra.NormalStarAlgHom.injective_of_factors`: injectivity of tensor products.
* `VonNeumannAlgebra.exists_tensor_antihom`: the tensor product of antihomomorphisms.
* `VonNeumannAlgebra.spatialTensor_antihom_ext`: they are fixed by their values on the factors.
-/

universe u

open TomitaTakesaki

noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor

variable {H K H' K' L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {M' : VonNeumannAlgebra H'}
  {N' : VonNeumannAlgebra K'} {P : VonNeumannAlgebra L}

/-- **A tensor product of injective normal homomorphisms is injective.** -/
theorem NormalStarAlgHom.injective_of_factors (ρ : NormalStarAlgHom M M')
    (σ : NormalStarAlgHom N N') (hρ : Function.Injective ρ) (hσ : Function.Injective σ)
    (Φ : NormalStarAlgHom (spatialTensor M N) (spatialTensor M' N'))
    (hl : ∀ x, Φ (leftFactor N x) = leftFactor N' (ρ x))
    (hr : ∀ y, Φ (rightFactor M y) = rightFactor M' (σ y)) : Function.Injective Φ := by
  let ρ₀ := IsNormalMap.toRange ρ.rep ρ.isNormal
  let σ₀ := IsNormalMap.toRange σ.rep σ.isNormal
  have hρ₀ : Function.Bijective ρ₀ :=
    ⟨fun x y h => hρ (Subtype.ext (congrArg Subtype.val h :)),
      IsNormalMap.toRange_surjective ρ.rep ρ.isNormal⟩
  have hσ₀ : Function.Bijective σ₀ :=
    ⟨fun x y h => hσ (Subtype.ext (congrArg Subtype.val h :)),
      IsNormalMap.toRange_surjective σ.rep σ.isNormal⟩
  obtain ⟨ρi, hρi, -⟩ := ρ₀.exists_inverse hρ₀
  obtain ⟨σi, hσi, -⟩ := σ₀.exists_inverse hσ₀
  obtain ⟨Φ₀, hl₀, hr₀⟩ := NormalStarAlgHom.exists_tensor ρ₀ σ₀
  obtain ⟨Ψ, hΨl, hΨr⟩ := NormalStarAlgHom.exists_tensor ρi σi
  have hid : Ψ.comp Φ₀ = NormalStarAlgHom.id (spatialTensor M N) := by
    refine spatialTensor_hom_ext (fun x => ?_) fun y => ?_
    · show Ψ (Φ₀ (leftFactor N x)) = leftFactor N x
      rw [hl₀, hΨl, show ρi (ρ₀ x) = x from congrArg (fun f => f x) hρi]
    · show Ψ (Φ₀ (rightFactor M y)) = rightFactor M y
      rw [hr₀, hΨr, show σi (σ₀ y) = y from congrArg (fun f => f y) hσi]
  have heq : Φ.rep = Φ₀.rep := by
    refine IsNormalMap.eq_of_eqOn_generators le_rfl Φ.rep Φ₀.rep Φ.isNormal Φ₀.isNormal ?_
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨leftFactor N ⟨x, hx⟩, rfl,
        (congrArg Subtype.val (hl ⟨x, hx⟩)).trans (congrArg Subtype.val (hl₀ ⟨x, hx⟩)).symm⟩
    · exact ⟨rightFactor M ⟨y, hy⟩, rfl,
        (congrArg Subtype.val (hr ⟨y, hy⟩)).trans (congrArg Subtype.val (hr₀ ⟨y, hy⟩)).symm⟩
  intro a b h
  have h₀ : Φ₀ a = Φ₀ b := Subtype.ext <| by
    rw [show (Φ₀ a : _ →L[ℂ] _) = Φ.rep a from (congrArg (fun f => f a) heq).symm,
      show (Φ₀ b : _ →L[ℂ] _) = Φ.rep b from (congrArg (fun f => f b) heq).symm]
    exact congrArg Subtype.val h
  calc a = Ψ (Φ₀ a) := (congrArg (fun f => f a) hid).symm
    _ = Ψ (Φ₀ b) := by rw [h₀]
    _ = b := congrArg (fun f => f b) hid

section Conjugations

variable {j : H ≃ₗᵢ⋆[ℂ] H} {k : K ≃ₗᵢ⋆[ℂ] K} (hj : ∀ v, j (j v) = v) (hk : ∀ v, k (k v) = v)
  {J : HilbertTensor H K ≃ₗᵢ⋆[ℂ] HilbertTensor H K}
  (hJ : ∀ x y, J (tensorVector x y) = tensorVector (j x) (k y))

include hk hJ in
/-- The transpose of `a ⊗ 1`. -/
theorem transpose_leftAmp (a : H →L[ℂ] H) :
    transpose J (leftAmp a : HilbertTensor H K →L[ℂ] _) = leftAmp (transpose j a) := by
  refine HilbertTensor.ext fun x y => ?_
  rw [transpose_apply, hJ, leftAmp_eq_map, star_map, star_one, map_tensorVector, hJ,
    leftAmp_tensorVector]
  simp [hk]

include hj hJ in
/-- The transpose of `1 ⊗ b`. -/
theorem transpose_rightAmp (b : K →L[ℂ] K) :
    transpose J (rightAmp b : HilbertTensor H K →L[ℂ] _) = rightAmp (transpose k b) := by
  refine HilbertTensor.ext fun x y => ?_
  rw [transpose_apply, hJ, rightAmp_eq_map, star_map, star_one, map_tensorVector, hJ,
    rightAmp_tensorVector]
  simp [hj]

end Conjugations

/-- **Normal antihomomorphisms have a tensor product**, an antihomomorphism, injective if they
are. -/
theorem exists_tensor_antihom (φ : M.toStarSubalgebra →ₗ[ℂ] M'.toStarSubalgebra)
    (ψ : N.toStarSubalgebra →ₗ[ℂ] N'.toStarSubalgebra) (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1)
    (hφs : ∀ x, φ (star x) = star (φ x)) (hψs : ∀ y, ψ (star y) = star (ψ y))
    (hφm : ∀ x x', φ (x * x') = φ x' * φ x) (hψm : ∀ y y', ψ (y * y') = ψ y' * ψ y)
    (hφn : IsNormalMap fun x => (φ x : H' →L[ℂ] H'))
    (hψn : IsNormalMap fun y => (ψ y : K' →L[ℂ] K'))
    (hφi : Function.Injective φ) (hψi : Function.Injective ψ) :
    ∃ Φ : (spatialTensor M N).toStarSubalgebra →ₗ[ℂ] (spatialTensor M' N').toStarSubalgebra,
      Φ 1 = 1 ∧ (∀ z, Φ (star z) = star (Φ z)) ∧ (∀ z z', Φ (z * z') = Φ z' * Φ z) ∧
        IsNormalMap (fun z => (Φ z : HilbertTensor H' K' →L[ℂ] HilbertTensor H' K')) ∧
          Function.Injective Φ ∧ (∀ x, Φ (leftFactor N x) = leftFactor N' (φ x)) ∧
            ∀ y, Φ (rightFactor M y) = rightFactor M' (ψ y) := by
  refine (exists_conjugation H).elim fun j hj => ?_
  refine (exists_conjugation K).elim fun k hk => ?_
  refine (exists_conjugation_tensor j k hj hk).elim fun J hJs => ?_
  have hJJ := hJs.1
  have hJ := hJs.2
  refine (exists_normalStarAlgHom_of_antihom hj φ hφ1 hφs hφm hφn).elim fun ρ hρ => ?_
  refine (exists_normalStarAlgHom_of_antihom hk ψ hψ1 hψs hψm hψn).elim fun σ hσ => ?_
  refine (NormalStarAlgHom.exists_tensor ρ σ).elim fun Θ hΘ => ?_
  have hΘl := hΘ.1
  have hΘr := hΘ.2
  have hinj : Function.Injective Θ := by
    refine NormalStarAlgHom.injective_of_factors ρ σ (fun a b h => ?_) (fun a b h => ?_) Θ hΘl hΘr
    · rw [hρ, hρ] at h
      have h' := congrArg (transpose j) (congrArg Subtype.val (hφi h))
      rw [transpose_transpose hj, transpose_transpose hj] at h'
      exact Subtype.ext h'
    · rw [hσ, hσ] at h
      have h' := congrArg (transpose k) (congrArg Subtype.val (hψi h))
      rw [transpose_transpose hk, transpose_transpose hk] at h'
      exact Subtype.ext h'
  have hmem : ∀ z : (spatialTensor M N).toStarSubalgebra,
      transpose J z.1 ∈ spatialTensor (generated (transpose j '' (M : Set (H →L[ℂ] H))))
        (generated (transpose k '' (N : Set (K →L[ℂ] K)))) := fun z => by
    refine generated_le ?_ (transpose_mem_generated hJJ z.2)
    rintro _ ⟨_, ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩, rfl⟩
    · rw [transpose_leftAmp hk hJ]
      exact leftAmp_mem_spatialTensor (subset_generated _ ⟨x, hx, rfl⟩)
    · rw [transpose_rightAmp hj hJ]
      exact rightAmp_mem_spatialTensor (subset_generated _ ⟨y, hy, rfl⟩)
  let op := spatialTensor (generated (transpose j '' (M : Set (H →L[ℂ] H))))
    (generated (transpose k '' (N : Set (K →L[ℂ] K))))
  let τ : (spatialTensor M N).toStarSubalgebra → op.toStarSubalgebra :=
    fun z => ⟨transpose J z.1, hmem z⟩
  have hτ1 : τ 1 = 1 := Subtype.ext (transpose_one hJJ)
  have hτs : ∀ z, τ (star z) = star (τ z) := fun z => Subtype.ext (transpose_star hJJ z.1)
  have hτm : ∀ z z', τ (z * z') = τ z' * τ z :=
    fun z z' => Subtype.ext (transpose_mul hJJ z.1 z'.1)
  have hτi : Function.Injective τ := fun z z' h => Subtype.ext <| by
    have h' : transpose J (transpose J z.1) = transpose J (transpose J z'.1) :=
      congrArg (transpose J) (congrArg Subtype.val h)
    rwa [transpose_transpose hJJ, transpose_transpose hJJ] at h'
  let Φ : (spatialTensor M N).toStarSubalgebra →ₗ[ℂ] (spatialTensor M' N').toStarSubalgebra :=
    { toFun := fun z => Θ.toStarAlgHom (τ z)
      map_add' := fun z z' => by
        rw [show τ (z + z') = τ z + τ z' from Subtype.ext (map_add (transpose J) z.1 z'.1), map_add]
      map_smul' := fun c z => by
        rw [show τ (c • z) = c • τ z from Subtype.ext (map_smul (transpose J) c z.1), map_smul]
        rfl }
  refine ⟨Φ, ?_, fun z => ?_, fun z z' => ?_,
    Θ.isNormal.comp_map (φ := τ) (isNormalMap_transpose hJJ _), hinj.comp hτi,
    fun x => ?_, fun y => ?_⟩
  · show Θ.toStarAlgHom (τ 1) = 1
    rw [hτ1, map_one]
  · show Θ.toStarAlgHom (τ (star z)) = star (Θ.toStarAlgHom (τ z))
    rw [hτs, map_star]
  · show Θ.toStarAlgHom (τ (z * z')) = Θ.toStarAlgHom (τ z') * Θ.toStarAlgHom (τ z)
    rw [hτm, map_mul]
  · show Θ (τ (leftFactor N x)) = _
    have hx : transpose j x.1 ∈ generated (transpose j '' (M : Set (H →L[ℂ] H))) :=
      subset_generated _ ⟨x.1, x.2, rfl⟩
    rw [show τ (leftFactor N x) = leftFactor _ ⟨transpose j x.1, hx⟩ from
      Subtype.ext (transpose_leftAmp hk hJ x.1), hΘl, hρ]
    exact congrArg (leftFactor N') (congrArg φ (Subtype.ext (transpose_transpose hj x.1)))
  · show Θ (τ (rightFactor M y)) = _
    have hy : transpose k y.1 ∈ generated (transpose k '' (N : Set (K →L[ℂ] K))) :=
      subset_generated _ ⟨y.1, y.2, rfl⟩
    rw [show τ (rightFactor M y) = rightFactor _ ⟨transpose k y.1, hy⟩ from
      Subtype.ext (transpose_rightAmp hj hJ y.1), hΘr, hσ]
    exact congrArg (rightFactor M') (congrArg ψ (Subtype.ext (transpose_transpose hk y.1)))

/-- Normal antihomomorphisms of `M ⊗̄ N` with the same values on the factors are equal. -/
theorem spatialTensor_antihom_ext
    (Φ Ψ : (spatialTensor M N).toStarSubalgebra →ₗ[ℂ] P.toStarSubalgebra)
    (hΦ1 : Φ 1 = 1) (hΦs : ∀ z, Φ (star z) = star (Φ z))
    (hΦm : ∀ z z', Φ (z * z') = Φ z' * Φ z) (hΦn : IsNormalMap fun z => (Φ z : L →L[ℂ] L))
    (hΨ1 : Ψ 1 = 1) (hΨs : ∀ z, Ψ (star z) = star (Ψ z))
    (hΨm : ∀ z z', Ψ (z * z') = Ψ z' * Ψ z) (hΨn : IsNormalMap fun z => (Ψ z : L →L[ℂ] L))
    (hl : ∀ x, Φ (leftFactor N x) = Ψ (leftFactor N x))
    (hr : ∀ y, Φ (rightFactor M y) = Ψ (rightFactor M y)) : Φ = Ψ := by
  obtain ⟨J, hJ⟩ := exists_conjugation (HilbertTensor H K)
  obtain ⟨f, hf⟩ := exists_normalStarAlgHom_of_antihom hJ Φ hΦ1 hΦs hΦm hΦn
  obtain ⟨g, hg⟩ := exists_normalStarAlgHom_of_antihom hJ Ψ hΨ1 hΨs hΨm hΨn
  have hfg : f.rep = g.rep := by
    refine IsNormalMap.eq_of_eqOn_generators (S := transpose J '' tensorGenerators M N) ?_
      f.rep g.rep f.isNormal g.isNormal ?_
    · refine generated_le ?_
      rintro _ ⟨z, hz, rfl⟩
      exact transpose_mem_generated hJ hz
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨⟨transpose J w,
        subset_generated _ ⟨w, subset_generated _ hw, rfl⟩⟩, rfl, congrArg Subtype.val ?_⟩
      show f _ = g _
      rw [hf, hg]
      rcases hw with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · have e := hl ⟨x, hx⟩
        convert e using 2 <;> exact Subtype.ext (transpose_transpose hJ _)
      · have e := hr ⟨y, hy⟩
        convert e using 2 <;> exact Subtype.ext (transpose_transpose hJ _)
  refine LinearMap.ext fun z => ?_
  have hmem : transpose J z.1 ∈ generated (transpose J ''
      (spatialTensor M N : Set (HilbertTensor H K →L[ℂ] HilbertTensor H K))) :=
    subset_generated _ ⟨z.1, z.2, rfl⟩
  let w : (generated (transpose J ''
      (spatialTensor M N : Set (HilbertTensor H K →L[ℂ] HilbertTensor H K)))).toStarSubalgebra :=
    ⟨transpose J z.1, hmem⟩
  have h : f w = g w := Subtype.ext (show f.rep w = g.rep w from DFunLike.congr_fun hfg w)
  rw [hf, hg] at h
  convert h using 2 <;> exact Subtype.ext (transpose_transpose hJ _).symm

end VonNeumannAlgebra
