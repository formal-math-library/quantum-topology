import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.VecG.DaggerModels
import Canon.Lemmas.TensorCat.VecG.Unitary
import Canon.Lemmas.TensorCat.VecGForgetAction
import Canon.TensorCat.UnitaryModule

/-!
# Change of group for `Vec_G^ω` over the complex numbers as a unitary tensor functor

For finite groups `H` and `G` and a homomorphism `φ : H →* G` compatible with 3-cocycles, the
change of group functor `TensorCat.VecG.pushforward φ` from `Vec_H` to `Vec_G` over `ℂ` is a
tensor functor and a unitary monoidal functor for the conjugate transpose. An object of `Vec_G`
whose degrees lie in the range of `φ` is unitarily isomorphic to a value of the functor, and the
functor is not full when `φ` is not injective.

The identity functor of `Vec_G`, from the conjugate transpose to the adjoint for the inner
products rescaled by the weights (`TensorCat.VecG.weightedAdjoint`), does not commute with the
daggers.

## Main results

* `TensorCat.VecG.isTensorFunctor_pushforward`, `TensorCat.VecG.isUnitaryMonoidalFunctor_pushforward`
* `TensorCat.VecG.exists_unitary_iso_pushforward`, `TensorCat.VecG.not_full_pushforward`
* `TensorCat.VecG.weightedDaggerCategory`, `TensorCat.VecG.weightedAdjoint_unitDiag_ne`
-/

universe v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

section Pushforward

variable {H : Type v} [Group H] {G : Type v} [Group G]
  {ωH : mulCocycles₃ H ℂˣ} {ωG : mulCocycles₃ G ℂˣ} (φ : CocycleHom ωH ωG)

/-- For finite groups the change of group functor is a tensor functor: it is linear and
faithful, and exact because its source is semisimple. -/
theorem isTensorFunctor_pushforward [Finite H] [Finite G] :
    IsTensorFunctor ℂ (pushforward φ) := by
  let := IsLocallyFinite.toAbelian ℂ (VecG ℂ ωG)
  have := preservesFiniteLimits_of_isSemisimple ℂ (pushforward φ)
  have := preservesFiniteColimits_of_isSemisimple ℂ (pushforward φ)
  exact IsTensorFunctor.of_instances (pushforward φ)

/-- The change of group functor is a unitary monoidal functor for the conjugate transpose. -/
theorem isUnitaryMonoidalFunctor_pushforward : IsUnitaryMonoidalFunctor (pushforward φ) :=
  ⟨fun _ _ f => pushforward_map_dagger φ f, fun X Y => dagger_μ_pushforward φ X Y,
    dagger_ε_pushforward φ⟩

/-- An object whose degrees lie in the range of the homomorphism is unitarily isomorphic to a
value of the change of group functor: choose preimages of the degrees and keep the basis. -/
theorem exists_unitary_iso_pushforward (X : VecG ℂ ωG)
    (h : ∀ i, X.deg i ∈ Set.range φ.toMonoidHom) :
    ∃ (Z : VecG ℂ ωH) (u : (pushforward φ).obj Z ≅ X), DaggerCategory.dagger u.hom = u.inv := by
  let Z : VecG ℂ ωH := Obj.of ℂ ωH X.ι fun i => (h i).choose
  let u : (pushforward φ).obj Z ≅ X :=
    monoIso (Equiv.refl X.ι) (degPreserving_pushChoose φ X h) (fun _ => 1)
  refine ⟨Z, u, ?_⟩
  have key := adjoint_mono (X := (pushforward φ).obj Z) (Y := X) (Equiv.refl X.ι)
    (degPreserving_pushChoose φ X h) (fun _ => ((1 : ℂˣ) : ℂ))
  have h2 : mono (X := X) (Y := (pushforward φ).obj Z) (Equiv.refl X.ι).symm
      (degPreserving_pushChoose φ X h).symm (fun _ => star ((1 : ℂˣ) : ℂ)) =
      mono (X := X) (Y := (pushforward φ).obj Z) (Equiv.refl X.ι).symm
        (degPreserving_pushChoose φ X h).symm (fun _ => (((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ)) :=
    mono_congr (fun _ => rfl) (fun _ => by simp)
  exact key.trans h2

/-- The degrees of an object isomorphic to a value of the change of group functor lie in the
range of the homomorphism. -/
theorem deg_mem_range_of_iso_pushforward {Z : VecG ℂ ωH} {X : VecG ℂ ωG}
    (u : (pushforward φ).obj Z ≅ X) (i : X.ι) : X.deg i ∈ Set.range φ.toMonoidHom :=
  (essImage_pushforward_iff φ X).1 ⟨Z, ⟨u⟩⟩ i

/-- The change of group functor along a homomorphism that is not injective is not full: for
`a ≠ b` with the same image, the lines of degrees `a` and `b` have no nonzero morphism and
their images are the same line. -/
theorem not_full_pushforward (hφ : ¬ Function.Injective φ.toMonoidHom) :
    ¬ (pushforward φ).Full := by
  intro hF
  obtain ⟨a, b, hab, hne⟩ : ∃ a b : H, φ.toMonoidHom a = φ.toMonoidHom b ∧ a ≠ b := by
    by_contra hcon
    exact hφ fun a b hab => by_contra fun hne => hcon ⟨a, b, hab, hne⟩
  let g : (pushforward φ).obj (single ℂ ωH a) ⟶ (pushforward φ).obj (single ℂ ωH b) :=
    ofMat (fun _ _ => 1) fun _ _ h => (h hab).elim
  obtain ⟨f, hf⟩ := (pushforward φ).map_surjective g
  have h0 : mat f PUnit.unit PUnit.unit = 0 := mat_eq_zero f hne
  have h1 : mat ((pushforward φ).map f) PUnit.unit PUnit.unit = mat g PUnit.unit PUnit.unit := by
    rw [hf]
  have h2 : mat f PUnit.unit PUnit.unit = 1 := h1
  rw [h0] at h2
  exact zero_ne_one h2

end Pushforward

section Weighted

variable {G : Type v} [Group G]

/-- The adjoint for the inner products rescaled by the weights, as a dagger on `Vec_G^ω`. -/
@[reducible]
noncomputable def weightedDaggerCategory (ω : mulCocycles₃ G ℂˣ) : DaggerCategory (VecG ℂ ω) where
  dagger :=
    { toFun := weightedAdjoint
      map_add' := weightedAdjoint_add
      map_smul' := weightedAdjoint_smul }
  dagger_comp := weightedAdjoint_comp
  dagger_dagger := weightedAdjoint_weightedAdjoint

variable {ω : mulCocycles₃ G ℂˣ}

/-- The weighted adjoint and the conjugate transpose differ on the diagonal morphism from the
unit object to the sum of two copies of it: the weights of source and target are `2` and `3`. -/
theorem weightedAdjoint_unitDiag_ne :
    weightedAdjoint (unitDiag (ω := ω)) ≠ adjoint (unitDiag (ω := ω)) := by
  intro h
  have h1 := congrArg (fun f => mat f (0 : Fin 2) PUnit.unit) h
  simp only [mat_weightedAdjoint_apply, mat_adjoint_apply, mat_unitDiag, weight_unit,
    weight_unitSum, star_one, mul_one] at h1
  norm_num at h1

end Weighted

end VecG

end TensorCat
