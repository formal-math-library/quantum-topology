import Canon.Lemmas.Subfactor.Haagerup.FusionTensor

/-!
# Fusion rules of the Haagerup type from a twist and a finite basis

Let `E` be a conditional expectation of a complex algebra `M` onto a subalgebra `N`, let `θ` be
an automorphism of `N` of order three, and let `Y` be the kernel of `E`, a bimodule over `N`.
Suppose that finite families `u`, `v`, `t` give a left basis of `Y` and a twist
`T y = ∑ l, θ (E (y u_l)) t_l` of order three that is `θ⁻¹`-linear on the right, and that
families `a`, `b` invert on generators the map
`y ⊗ y' ↦ (E (y y'), y y' - E (y y'), G 1 y y', G 2 y y')` built from the pairings
`Subfactor.fusionPairing`. Then `Y` and the bimodule `S` of `θ` obey the fusion rules of the
Haagerup subfactor: `M ≅ N ⊕ Y`, `S ⊗ Y ≅ Y ⊗ S ⊗ S` and
`Y ⊗ Y ≅ N ⊕ Y ⊕ S ⊗ Y ⊕ S ⊗ S ⊗ Y`.

The kernel with its right action twisted by `θ⁻¹`, `θ⁻²` is `S ⊗ Y`, `S ⊗ S ⊗ Y` through the
twist `T` and its square (`Subfactor.kerBimod.nonempty_twisted_tensor_iso`), and it is `Y ⊗ S ⊗ S`
for `θ⁻¹ = θ²` (`Subfactor.kerBimod.nonempty_tensor_twisted_iso`); the tensor square is
`Subfactor.nonempty_tensor_iso_of_twist`.

## Main results

* `Subfactor.exists_fusion_of_twist`: the three fusion rules.
-/

open CategoryTheory MonoidalCategory Limits MulOpposite TensorProduct

namespace Subfactor

universe u

variable {M : Type u} [Ring M] [Algebra ℂ M]

/-- The two fusion rules of the Haagerup type that involve the twisted objects, from the
isomorphisms with the twisted kernels, in a monoidal category with direct sums. -/
theorem nonempty_fusion_of_iso {C : Type*} [Category C] [MonoidalCategory C]
    [HasZeroMorphisms C] [HasBinaryBiproducts C] {S S₂ Y Y₁ Y₂ : C} (eS : S ⊗ Y ≅ Y₁)
    (e₂ : S ⊗ S ≅ S₂) (eS₂ : S₂ ⊗ Y ≅ Y₂) (eY : Y ⊗ S₂ ≅ Y₁)
    (e : Y ⊗ Y ≅ (𝟙_ C ⊞ Y) ⊞ (Y₁ ⊞ Y₂)) :
    Nonempty (S ⊗ Y ≅ Y ⊗ (S ⊗ S)) ∧
      Nonempty (Y ⊗ Y ≅ (𝟙_ C ⊞ Y) ⊞ ((S ⊗ Y) ⊞ ((S ⊗ S) ⊗ Y))) :=
  ⟨⟨eS ≪≫ eY.symm ≪≫ whiskerLeftIso Y e₂.symm⟩,
    ⟨e ≪≫ biprod.mapIso (Iso.refl _)
      (biprod.mapIso eS.symm (whiskerRightIso e₂ Y ≪≫ eS₂).symm)⟩⟩

/-- **Fusion rules from a twist and a finite basis.** Let `E` be a conditional expectation of
`M` onto the subalgebra `N`, `θ` an automorphism of `N` of order three, and `u`, `v`, `t`, `a`,
`b` finite families as below. Then the kernel `Y` of `E`, as a bimodule over `N`, and the
bimodule `S` of `θ` satisfy `M ≅ N ⊕ Y`, `S ⊗ Y ≅ Y ⊗ S ⊗ S` and
`Y ⊗ Y ≅ N ⊕ Y ⊕ S ⊗ Y ⊕ S ⊗ S ⊗ Y`. -/
theorem exists_fusion_of_twist (N : Subalgebra ℂ M) (E : M →ₗ[ℂ] M) (hEN : ∀ x, E x ∈ N)
    (hE1 : ∀ a ∈ N, E a = a) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
    (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)
    (θ : ↥N ≃ₐ[ℂ] ↥N) (hθ : ∀ n, θ (θ (θ n)) = n)
    {ι : Type} [Fintype ι] (u v t a : ι → M) (b : Fin 3 → ι → ι → M)
    (hv : ∀ i, E (v i) = 0) (ht : ∀ i, E (t i) = 0) (ha : ∀ i, E (a i) = 0)
    (hb : ∀ g l i, E (b g l i) = 0)
    -- `v` is a left basis of the kernel of `E`, with coefficients `E (y u_i)`
    (hbasis : ∀ y, E y = 0 → ∑ i, E (y * u i) * v i = y)
    -- the twist: right-twisted by `θ⁻¹` on the basis, and of order three
    (hT2 : ∀ k, ∀ n : ↥N, fusionTwist N E hEN θ u t (v k * n) = t k * (θ.symm n : ↥N))
    (hT3 : ∀ k, fusionTwist N E hEN θ u t (fusionTwist N E hEN θ u t (t k)) = v k)
    -- the inverse of `y ⊗ y' ↦ (G 0 y y', G 1 y y', G 2 y y')` on generators
    (ha1 : ∑ i, a i * v i = 1)
    (ha2 : ∀ g : Fin 3, g ≠ 0 → ∑ i, fusionPairing N E hEN θ u t g (a i) (v i) = 0)
    (hb1 : ∀ g l, ∑ i, b g l i * v i = if g = 0 then v l else 0)
    (hb2 : ∀ g l, ∀ g' : Fin 3, g' ≠ 0 →
      ∑ i, fusionPairing N E hEN θ u t g' (b g l i) (v i) = if g = g' then v l else 0)
    (hinv : ∀ k j i, E (v k * v j) * a i +
        ∑ g : Fin 3, ∑ l, E ((if g = 0 then v k * v j - E (v k * v j)
          else fusionPairing N E hEN θ u t g (v k) (v j)) * u l) * b g l i =
      v k * E (v j * u i))
    (S : BimodCatB ℂ ↥N) (hS : S = algBimod (AlgHom.id ℂ ↥N) (θ : ↥N →ₐ[ℂ] ↥N)) :
    ∃ Y : BimodCatB ℂ ↥N,
      Nonempty (inclusionBimodule N ≅ 𝟙_ (BimodCatB ℂ ↥N) ⊞ Y) ∧
      Nonempty (S ⊗ Y ≅ Y ⊗ (S ⊗ S)) ∧
      Nonempty (Y ⊗ Y ≅ (𝟙_ (BimodCatB ℂ ↥N) ⊞ Y) ⊞ ((S ⊗ Y) ⊞ ((S ⊗ S) ⊗ Y))) := by
  subst hS
  set θ' : ↥N →ₐ[ℂ] ↥N := (θ : ↥N →ₐ[ℂ] ↥N) with hθ'
  set T := fusionTwistₗ N E hEN θ u t with hTdef
  have hT : IsKerTwist N E θ' (θ.symm : ↥N →ₐ[ℂ] ↥N) T :=
    isKerTwist_fusionTwistₗ hEN hEl ht hbasis hT2
  have hTT := hT.comp hT
  have hcube : ∀ y, E y = 0 → T (T (T y)) = y := fun y hy => by
    rw [hTdef, fusionTwistₗ_apply, fusionTwistₗ_apply, fusionTwistₗ_apply,
      fusionTwist_fusionTwist_fusionTwist hEN hEl hθ hbasis hT3 hy]
  have hsymm : (θ.symm : ↥N →ₐ[ℂ] ↥N) = θ'.comp θ' :=
    AlgHom.ext fun n => θ.injective (by
      show θ (θ.symm n) = θ (θ (θ n))
      rw [AlgEquiv.apply_symm_apply, hθ])
  obtain ⟨eA1⟩ := kerBimod.nonempty_twisted_tensor_iso N E hEl hEr hT θ.surjective
    (F' := T ∘ₗ T) hTT.map_ker hcube hcube
  obtain ⟨eA2⟩ := kerBimod.nonempty_twisted_tensor_iso N E hEl hEr hTT
    (θ.surjective.comp θ.surjective) (F' := T) hT.map_ker hcube hcube
  obtain ⟨eB⟩ := kerBimod.nonempty_tensor_twisted_iso N E hEl hEr (θ'.comp θ')
  obtain ⟨e1⟩ := kerBimod.nonempty_inclusionBimodule_iso N E hEl hEr hEN hE1
  obtain ⟨e4⟩ := nonempty_tensor_iso_of_twist N E hEN hE1 hEl hEr θ hθ u v t a b hv ht ha hb
    hbasis hT2 ha1 ha2 hb1 hb2 hinv (kerBimod N E hEl hEr (AlgHom.id ℂ ↥N))
    (kerBimod N E hEl hEr (θ.symm : ↥N →ₐ[ℂ] ↥N))
    (kerBimod N E hEl hEr ((θ.symm : ↥N →ₐ[ℂ] ↥N).comp (θ.symm : ↥N →ₐ[ℂ] ↥N)))
    (kerBimod.val _).toAddMonoidHom (kerBimod.val_injective _)
    (fun m => ⟨fun h => ⟨kerBimod.mk _ m h, rfl⟩, fun ⟨y, hy⟩ => hy ▸ kerBimod.map_val _ y⟩)
    (fun n n' y => kerBimod.val_smul _ n (op n') y)
    (kerBimod.val _).toAddMonoidHom (kerBimod.val_injective _)
    (fun m => ⟨fun h => ⟨kerBimod.mk _ m h, rfl⟩, fun ⟨y, hy⟩ => hy ▸ kerBimod.map_val _ y⟩)
    (fun n n' y => kerBimod.val_smul _ n (op n') y)
    (kerBimod.val _).toAddMonoidHom (kerBimod.val_injective _)
    (fun m => ⟨fun h => ⟨kerBimod.mk _ m h, rfl⟩, fun ⟨y, hy⟩ => hy ▸ kerBimod.map_val _ y⟩)
    (fun n n' y => kerBimod.val_smul _ n (op n') y)
  exact ⟨kerBimod N E hEl hEr (AlgHom.id ℂ ↥N),
    ⟨e1 ≪≫ (BimodCatB.biprodIsoProd (𝟙_ (BimodCatB ℂ ↥N))
      (kerBimod N E hEl hEr (AlgHom.id ℂ ↥N))).symm⟩,
    nonempty_fusion_of_iso (C := BimodCatB ℂ ↥N) eA1 (algBimod.twistIso θ' θ') eA2
      (hsymm ▸ eB) e4⟩

end Subfactor
