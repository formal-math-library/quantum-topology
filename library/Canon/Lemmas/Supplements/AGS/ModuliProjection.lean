import Canon.DefectTQFT.AGS.MappingClassAction
import Canon.Lemmas.Supplements.AGS.ModuliStar

/-!
# The `*` of the moduli algebra

Every map onto the part of the invariant elements of the loop algebra that the labels cut out is the
projection onto a `*`-algebra, the moduli algebra.  Over a category with adjoints that make it
unitary the projection determines the `*`.  This is the conjugate transposition of matrices, and it
carries the characters of the loops to those of the dual objects.

## Main results

* `Supplements.AGS.isModuliProjection`: the maps that are projections onto the moduli algebra.
* `Supplements.AGS.exists_star_iff`: the projection determines the `*`.
* `Supplements.AGS.exists_algEquiv_star`: the `*`-algebra of matrices.
* `Supplements.AGS.star_loopCharacter`: the `*` of the characters of the loops.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat
open _root_.AGS FurtherTheory.AGS
open DefectTQFT.AGS (IsModuliProjection)

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor

namespace Supplements.AGS

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ κ : 𝟭 C ≅ 𝟭 C}
  {F : BraidedCategory.CoendAlgebra C} [∀ X : C, (tensorLeft X).IsLeftAdjoint] {g m : ℕ}
  {K : Fin m → TensorCat.SimpleClass C} {𝔸 : Type*} [Semiring 𝔸] [Algebra ℂ 𝔸]
  {π : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] 𝔸}

/-- **A map onto the part cut out by the labels is the projection onto the moduli algebra**, for its
target has a `*` that the map respects. -/
theorem isModuliProjection (h : IsModular ℂ θ) (hκ : κ ≪≫ κ = θ.symm)
    {M : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)
    (hπ : IsCornerMap ℂ (markedProjection ℂ κ F g (K ∘ Fin.rev) M) π) :
    IsModuliProjection ℂ θ F g K π := by
  have := h.1.1
  obtain ⟨I, hI, hs⟩ := exists_starRing h hκ hM hπ
  exact ⟨h, fun a _ _ f => by simp, κ, M, hκ, hM, hπ, I, hI,
    fun {_ d hd} s h' => hs d hd κ s hκ h'⟩

section Unitary

variable [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C]
  {s : ∀ X Y : C, (X ⟶ Y ⊗ (graphAlgebra F g m).X) → (Y ⟶ X ⊗ (graphAlgebra F g m).X)}

/-- **The projection determines the `*` of the moduli algebra**, and this is conjugate-linear. -/
theorem exists_star_iff (hπ : IsModuliProjection ℂ θ F g K π) (hκ : κ ≪≫ κ = θ.symm)
    (hs : IsGraphStar κ F g m s) : ∃ I : StarRing 𝔸, StarModule ℂ 𝔸 ∧
      ∀ J : StarRing 𝔸, (∀ x, π (invariantStar s x) = star (π x)) ↔ J = I := by
  obtain ⟨h, -, κ₀, M, h₀, -, hc, I, hI, hstar⟩ := hπ
  obtain ⟨s₀, h'⟩ := exists_isGraphStar_iff (κ := κ₀) (by rwa [h₀, Iso.symm_symm_eq]) F g m
  have key : ∀ x, π (invariantStar s x) = I.star (π x) := fun x => by
    rw [invariantStar_eq ‹_› ‹_› (hκ.trans h₀.symm) (by rwa [hκ, Iso.symm_symm_eq]) hs
      ((h' s₀).2 rfl)]
    exact hstar s₀ ((h' s₀).2 rfl) x
  refine ⟨I, hI, fun J => ⟨fun hJ => ?_, fun e => e ▸ key⟩⟩
  have e' : ∀ x : 𝔸, J.star x = I.star x := fun x => by
    obtain ⟨x, rfl⟩ := hc.1 x
    exact (hJ x).symm.trans (key x)
  obtain @⟨@⟨@⟨⟨σ⟩, _⟩, _⟩, _⟩ := J
  obtain @⟨@⟨@⟨⟨τ⟩, _⟩, _⟩, _⟩ := I
  obtain rfl : σ = τ := funext e'
  rfl

/-- **The moduli `*`-algebra is that of the complex matrices** with conjugate transposition.  Their
size is the number of states. -/
theorem exists_algEquiv_star {𝔸 : Type*} [Ring 𝔸] [StarRing 𝔸] [Algebra ℂ 𝔸]
    {π : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] 𝔸} (hπ : IsModuliProjection ℂ θ F g K π)
    (hκ : κ ≪≫ κ = θ.symm) (hs : IsGraphStar κ F g m s)
    (hstar : ∀ x, π (invariantStar s x) = star (π x)) {n : ℕ}
    (hn : Module.finrank ℂ (𝟙_ C ⟶ labelSpace F g (K ∘ Fin.rev)) = n) :
    ∃ φ : 𝔸 ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ, ∀ x, φ (star x) = star (φ x) := by
  obtain ⟨h, -, κ₀, M, h₀, hM, hc, -⟩ := hπ
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ C
  have : Finite (TensorCat.SimpleClass C) := h.2.1
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  obtain ⟨s₀, h'⟩ := exists_isGraphStar_iff (κ := κ₀) (by rwa [h₀, Iso.symm_symm_eq]) F g m
  refine FurtherTheory.AGS.exists_algEquiv_star h h₀ hM hc ((h' s₀).2 rfl) (fun x => ?_) hn
  rw [← hstar, invariantStar_eq ‹_› ‹_› (h₀.trans hκ.symm) (by rwa [h₀, Iso.symm_symm_eq])
    ((h' s₀).2 rfl) hs]

/-- **The `*` carries the characters of a loop to those of the dual objects.** -/
theorem star_loopCharacter [StarRing 𝔸] (h : IsModular ℂ θ) (hκ : κ ≪≫ κ = θ.symm)
    (hs : IsGraphStar κ F g m s) (hstar : ∀ x, π (invariantStar s x) = star (π x))
    (i : Fin (2 * g + m)) (a : TensorCat.SimpleClass C) :
    star (π (quantumCharacter κ (loopMonodromy κ (graphPattern g m) F i) a.out)) =
      π (quantumCharacter κ (loopMonodromy κ (graphPattern g m) F i)
        (TensorCat.SimpleClass.dual ℂ a).out) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ C
  have : Finite (TensorCat.SimpleClass C) := h.2.1
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  rw [← hstar]
  exact congrArg π (star_quantumCharacter (by rwa [hκ, Iso.symm_symm_eq]) hs (.inr ⟨i, rfl⟩) a)

end Unitary

end Supplements.AGS
