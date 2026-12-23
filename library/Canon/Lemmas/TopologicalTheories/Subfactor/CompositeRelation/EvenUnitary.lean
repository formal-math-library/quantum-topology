/-
The squared norms of the even bimodules of an inclusion with a conditional expectation.
-/
import Canon.Lemmas.Subfactor.EvenPartUnitary
import Canon.Lemmas.TensorCat.CStar.FPTrace
import Canon.Lemmas.TensorCat.CStar.StandardPairing
import Canon.Lemmas.TensorCat.Equivalence.GlobalDim
import Canon.Lemmas.TensorCat.FPdimValues

/-!
# Pseudo-unitarity of the even bimodules

The even bimodules with inner products are a C*-fusion category when they are finitely many, and the
squared norm of a simple even bimodule is the square of its Frobenius–Perron dimension.

## Main results

* `FarTopology.Subfactor.squaredNorm_eq_FPdim_sq_of_isTensorEquivalent`: the squared norms in a
  fusion category equivalent to a C*-fusion category.
* `FarTopology.Subfactor.exists_isCStarFusion_isTensorEquivalent_evenBimod`: the C*-model.
* `FarTopology.Subfactor.squaredNorm_evenBimod_eq_FPdim_sq`: those of even bimodules.
-/

open CategoryTheory MonoidalCategory TensorProduct MulOpposite TensorCat Subfactor ModuleCat.Algebra
open TensorCat.DaggerCategory (dagger)

noncomputable section

universe u v v₂ u₂

namespace FarTopology.Subfactor

section Transfer

variable {U : Type u} [Category.{v} U] [Preadditive U] [Linear ℂ U] [MonoidalCategory U]
  [IsFusion ℂ U] [DaggerCategory U] [IsCStarFusion U]

/-- In a C*-fusion category the squared norm of a simple object is the square of its
Frobenius–Perron dimension. -/
theorem squaredNorm_eq_FPdim_sq [RightRigidCategory U] (a : U) [Simple a] :
    squaredNorm ℂ a = (FPdim a : ℂ) ^ 2 := by
  obtain ⟨b, p, hr, hl⟩ := exists_exactPairing_fpTrace a
  let := p
  let q : ExactPairing b a := daggerExactPairing a b
  have h₁ : Pivotal.rightTrace a b (𝟙 a) = (FPdim a : ℂ) • 𝟙 (𝟙_ U) := by
    rw [← fpTrace_id, ← hr]
    rfl
  have h₂ : Pivotal.leftTrace a b (𝟙 a) = (FPdim a : ℂ) • 𝟙 (𝟙_ U) := by
    rw [← fpTrace_id, ← hl]
    rfl
  rw [squaredNorm_eq_mul_of_exactPairing ℂ a b h₂ h₁, sq]

/-- A fusion category equivalent to a C*-fusion category has the squared norms of one. -/
theorem squaredNorm_eq_FPdim_sq_of_isTensorEquivalent {D : Type u₂} [Category.{v₂} D]
    [Preadditive D] [Linear ℂ D] [MonoidalCategory D] [RightRigidCategory D] [IsFusion ℂ D]
    (h : IsTensorEquivalent ℂ U D) (a : D) [Simple a] :
    squaredNorm ℂ a = (FPdim a : ℂ) ^ 2 := by
  obtain ⟨F, hF, hFt, hFe⟩ := h
  have := hFt.1
  have := hFt.2.1
  let : RigidCategory U := IsMultitensor.rigidCategory ℂ U
  let b := F.inv.obj a
  let e : F.obj b ≅ a := F.asEquivalence.counitIso.app a
  have : Simple b := simple_obj F.inv a
  have : Simple (F.obj b) := simple_obj F b
  rw [← squaredNorm_eq_of_iso ℂ e, squaredNorm_map ℂ F b, squaredNorm_eq_FPdim_sq b,
    ← FrobeniusPerron.FPdim_map_obj ℂ ℂ F b, FrobeniusPerron.FPdim_eq_of_iso e]

end Transfer

variable {B : Type u} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B] [IsStarDefinite B]
  {N : Subalgebra ℂ B}

/-- **The C*-model of the even bimodules**: those with a chosen inner product, when the even
bimodules of an inclusion with a conditional expectation form a fusion category. -/
theorem exists_isCStarFusion_isTensorEquivalent_evenBimod (hN : ∀ a ∈ N, star a ∈ N)
    {E : B →ₗ[ℂ] B} (hEN : ∀ x, E x ∈ N) (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)
    (hEstar : ∀ x, E (star x) = star (E x)) {ι : Type} [Fintype ι] (b : ι → B)
    (hb : ∀ x, ∑ j, b j * E (star (b j) * x) = x) [IsFusion ℂ (EvenBimod N)] :
    ∃ (U : Type (u + 1)) (_ : Category.{u} U) (_ : Preadditive U) (_ : Linear ℂ U)
      (_ : MonoidalCategory U) (_ : IsFusion ℂ U) (_ : DaggerCategory U) (_ : IsCStarFusion U),
      IsTensorEquivalent ℂ U (EvenBimod N) := by
  let _ := starRingOfStarMem N hN
  have := starModule_of_starMem N hN
  have := isStarDefinite_of_starMem N hN
  have : IsFusion ℂ (IsEvenBimodule N).FullSubcategory := ‹IsFusion ℂ (EvenBimod N)›
  have hEnd : ∀ Y : BimodCatB ℂ N, IsEvenBimodule N Y → Module.Finite ℂ (Y ⟶ Y) := fun Y hY => by
    have h1 : Module.Finite ℂ ((⟨Y, hY⟩ : (IsEvenBimodule N).FullSubcategory) ⟶ ⟨Y, hY⟩) :=
      IsLocallyFinite.finite_hom _ _
    exact h1.equiv InducedCategory.homLinearEquiv
  have hM := nonempty_bimodForm_inclusionBimodule N hN hEN hEr hEstar b hb
  have he : IsTensorEquivalent ℂ (FormBimod (IsEvenBimodule N)) (EvenBimod N) :=
    FormBimod.isTensorEquivalent (IsEvenBimodule N) fun _ hX =>
      IsEvenBimodule.nonempty_bimodForm hM hEnd hX
  have : IsFusion ℂ (FormBimod (IsEvenBimodule N)) := he.symm.isFusion
  have := FormBimod.isUnitaryFusion (IsEvenBimodule N)
  exact ⟨FormBimod (IsEvenBimodule N), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, FurtherNotions.isCStarFusion _, he⟩

/-- **The even bimodules are pseudo-unitary.** For a subalgebra closed under a definite
involution with a conditional expectation that commutes with it and a finite basis, if the even
bimodules form a fusion category, the squared norm of a simple one is the square of its
Frobenius–Perron dimension. -/
theorem squaredNorm_evenBimod_eq_FPdim_sq (hN : ∀ a ∈ N, star a ∈ N) {E : B →ₗ[ℂ] B}
    (hEN : ∀ x, E x ∈ N) (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)
    (hEstar : ∀ x, E (star x) = star (E x)) {ι : Type} [Fintype ι] (b : ι → B)
    (hb : ∀ x, ∑ j, b j * E (star (b j) * x) = x) [RightRigidCategory (EvenBimod N)]
    [IsFusion ℂ (EvenBimod N)] (a : EvenBimod N) [Simple a] :
    squaredNorm ℂ a = (FPdim a : ℂ) ^ 2 := by
  obtain ⟨U, _, _, _, _, _, _, _, he⟩ :=
    exists_isCStarFusion_isTensorEquivalent_evenBimod hN hEN hEr hEstar b hb
  exact squaredNorm_eq_FPdim_sq_of_isTensorEquivalent he a

end FarTopology.Subfactor
