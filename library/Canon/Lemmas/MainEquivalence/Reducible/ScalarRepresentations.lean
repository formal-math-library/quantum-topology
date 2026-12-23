import Canon.ClassicalLanglands.AdjointComodule
import Canon.ClassicalLanglands.Representation.Character
import Canon.Lemmas.Comodule.Exact
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Representations through scalars

An affine group acts on a line through a character, so the line is the restriction of a
representation of the multiplicative group.

## Main results

* `FDComod.isGroupLikeElem_of_coact`: the function of the action is group-like.
* `FDComod.nonempty_iso_of_coact`: this function determines a line.
* `FDComod.exists_iso_restrict_character`: the map to the multiplicative group.
-/

noncomputable section

universe u

open scoped TensorProduct

namespace FDComod

variable {k L : Type u} [Field k] [CommRing L]

/-- The function by which a group acts on a representation through scalars is group-like. -/
theorem isGroupLikeElem_of_coact [Bialgebra k L] (W : FDComod k L) [Nontrivial W] {a : L}
    (ha : ∀ w : W, W.coact w = w ⊗ₜ[k] a) : IsGroupLikeElem k a := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hw
  have h₁ := congrArg (fun x => TensorProduct.lid k k (f.rTensor k x)) (W.counit_apply w)
  have h₂ := congrArg (fun x => TensorProduct.lid k (L ⊗[k] L) (f.rTensor (L ⊗[k] L) x))
    (W.coassoc_apply w)
  simp only [ha, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.lid_tmul, hf, one_smul] at h₁ h₂
  exact ⟨h₁, h₂.symm⟩

/-- A representation of dimension one is determined by the function of the action. -/
theorem nonempty_iso_of_coact [Bialgebra k L] {V W : FDComod k L} (hV₁ : Module.finrank k V = 1)
    (hW₁ : Module.finrank k W = 1) {a : L} (hV : ∀ v : V, V.coact v = v ⊗ₜ[k] a)
    (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] a) : Nonempty (V ≅ W) := by
  let e : V ≃ₗ[k] W := LinearEquiv.ofFinrankEq V W (hV₁.trans hW₁.symm)
  refine ⟨isoOfBijective (ofHom e.toLinearMap (LinearMap.ext fun v => ?_)) e.bijective⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hV, LinearMap.rTensor_tmul]
  exact hW _

/-- A one-dimensional representation of a group is the restriction of a character of the
multiplicative group. -/
theorem exists_iso_restrict_character [HopfAlgebra k L] (W : FDComod k L)
    (hW : Module.finrank k W = 1) {a : L} (ha : ∀ w : W, W.coact w = w ⊗ₜ[k] a) :
    ∃ π : AddMonoidAlgebra k (ULift.{u} ℤ) →ₐc[k] L, π (AddMonoidAlgebra.single ⟨1⟩ 1) = a ∧
      Nonempty ((character k (⟨1⟩ : ULift.{u} ℤ)).restrict π.toCoalgHom ≅ W) := by
  have := Module.nontrivial_of_finrank_pos (hW.symm ▸ one_pos : 0 < Module.finrank k W)
  let g : GroupLike k L := ⟨a, W.isGroupLikeElem_of_coact ha⟩
  let π : AddMonoidAlgebra k (ULift.{u} ℤ) →ₐc[k] L :=
    (MonoidAlgebra.liftGroupLikeBialgHom.comp (MonoidAlgebra.mapDomainBialgHom k
      ((zpowersHom (GroupLike k L) g).comp AddEquiv.ulift.toAddMonoidHom.toMultiplicative))).comp
      (BialgHomClass.toBialgHom (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k (ULift.{u} ℤ)))
  have hπ : π (AddMonoidAlgebra.single ⟨1⟩ 1) = (g ^ AddEquiv.ulift (⟨1⟩ : ULift.{u} ℤ)).val := by
    simp [π, MonoidAlgebra.liftGroupLikeBialgHom]
  replace hπ := hπ.trans (congrArg GroupLike.val (zpow_one g))
  obtain ⟨e⟩ : Nonempty (k ≃ₗ[k] W) :=
    ⟨LinearEquiv.ofFinrankEq k W ((Module.finrank_self k).trans hW.symm)⟩
  refine ⟨π, hπ, ⟨isoOfBijective (ofHom e.toLinearMap (LinearMap.ext fun c => ?_)) e.bijective⟩⟩
  exact (ha _).trans (congrArg (e c ⊗ₜ[k] ·) hπ.symm)

end FDComod

end
