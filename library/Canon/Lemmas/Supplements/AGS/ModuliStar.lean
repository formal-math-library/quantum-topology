import Canon.Lemmas.FurtherTheory.AGS.ModuliStar
import Canon.Lemmas.Supplements.AGS.StarIndependence

/-!
# The moduli algebra is a `*`-algebra

The moduli algebra of a complex modular category has a `*` that the projection from the invariant
elements of the graph algebra respects for every choice of adjoints of the morphisms.

## Main results

* `Supplements.AGS.exists_starRing`: this `*`.
* `Supplements.AGS.existsUnique_starRing`: it is unique if the category has adjoints.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat
open _root_.AGS FurtherTheory.AGS

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor

namespace Supplements.AGS

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] {θ κ : 𝟭 C ≅ 𝟭 C}
  {F : BraidedCategory.CoendAlgebra C} [∀ X : C, (tensorLeft X).IsLeftAdjoint] {g m : ℕ}
  {K : Fin m → TensorCat.SimpleClass C} {𝔸 : Type*} [Semiring 𝔸] [Algebra ℂ 𝔸]
  {M : Monodromy (graphAlgebra F g m).X} {e : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] 𝔸}

/-- **The moduli algebra of a complex modular category is a `*`-algebra**: it has a `*` that the
projection onto it respects for every choice of adjoints of the morphisms that makes the category
unitary. -/
theorem exists_starRing (h : IsModular ℂ θ) (hκ : κ ≪≫ κ = θ.symm)
    (hM : IsBoundaryMonodromy κ F g m M) (he : IsCornerMap ℂ (markedProjection ℂ κ F g K M) e) :
    ∃ _ : StarRing 𝔸, StarModule ℂ 𝔸 ∧ ∀ d : DaggerCategory C,
      @IsUnitaryBraidedFusion C _ _ _ _ _ _ d → ∀ (c : 𝟭 C ≅ 𝟭 C) s, c ≪≫ c = θ.symm →
        @IsGraphStar C _ _ _ _ _ _ d c F _ g m s → ∀ x, e (invariantStar s x) = star (e x) := by
  have h' : IsModular ℂ (κ ≪≫ κ).symm := by rwa [hκ, Iso.symm_symm_eq]
  by_cases hd : ∃ d : DaggerCategory C, @IsUnitaryBraidedFusion C _ _ _ _ _ _ d
  · obtain ⟨d, hd⟩ := hd
    obtain ⟨⟨s, hs⟩, t, ht, -⟩ := inheritsStar h' hM he _ d (RingEquiv.refl ℂ) (fun _ _ _ _ => rfl)
      ⟨inferInstance, hd⟩
    refine ⟨t, ⟨ht.1⟩, fun d' hd' c s' hc hs' x => ?_⟩
    rw [← invariantStar_eq hd hd' (hκ.trans hc.symm) h' hs hs', ht.2 s hs]
  · have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
    have := IsLocallyFinite.hasFiniteBiproducts ℂ C
    have : Finite (TensorCat.SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
    have := Fintype.ofFinite (TensorCat.SimpleClass C)
    have := IsLocallyFinite.finite_hom (k := ℂ) (𝟙_ C) (labelSpace F g K)
    let _ : Ring 𝔸 := Algebra.semiringToRing ℂ
    obtain ⟨act, ha⟩ := exists_markedAction h F g m
    obtain ⟨-, -, f, hf⟩ := ha.isCornerAlgebra_markedProjection h hκ hM K (LinearEquiv.refl ℂ _)
    obtain ⟨φ, -⟩ := exists_algEquiv_of_isCornerMap he hf
    let ψ := φ.trans (algEquivMatrix (Module.finBasis ℂ (𝟙_ C ⟶ labelSpace F g K)))
    let I : StarRing 𝔸 :=
      { star x := ψ.symm (star (ψ x))
        star_involutive x := by simp
        star_mul x y := by simp
        star_add x y := by simp }
    refine ⟨I, ⟨fun a x => ?_⟩, fun d hd' => absurd ⟨d, hd'⟩ hd⟩
    show ψ.symm (star (ψ (a • x))) = star a • ψ.symm (star (ψ x))
    rw [map_smul, star_smul, map_smul]

/-- **The `*` of the moduli algebra is unique** if some adjoints make the category unitary. -/
theorem existsUnique_starRing (h : IsModular ℂ θ) (hκ : κ ≪≫ κ = θ.symm)
    (hM : IsBoundaryMonodromy κ F g m M) (he : IsCornerMap ℂ (markedProjection ℂ κ F g K M) e)
    (hd : ∃ d : DaggerCategory C, @IsUnitaryBraidedFusion C _ _ _ _ _ _ d) :
    ∃! _ : StarRing 𝔸, ∀ d : DaggerCategory C,
      @IsUnitaryBraidedFusion C _ _ _ _ _ _ d → ∀ (c : 𝟭 C ≅ 𝟭 C) s, c ≪≫ c = θ.symm →
        @IsGraphStar C _ _ _ _ _ _ d c F _ g m s → ∀ x, e (invariantStar s x) = star (e x) := by
  obtain ⟨d, hd⟩ := hd
  obtain ⟨I, -, hI⟩ := exists_starRing h hκ hM he
  obtain ⟨s, hs⟩ := @exists_isGraphStar_iff C _ _ _ d _ _ _ _ hd _ κ
    (by rwa [hκ, Iso.symm_symm_eq]) F g m
  refine ⟨I, hI, fun J hJ => ?_⟩
  have e' : ∀ x : 𝔸, J.star x = I.star x := fun x => by
    obtain ⟨x, rfl⟩ := he.1 x
    exact (hJ d hd κ s hκ ((hs s).2 rfl) x).symm.trans (hI d hd κ s hκ ((hs s).2 rfl) x)
  obtain @⟨@⟨@⟨⟨σ⟩, _⟩, _⟩, _⟩ := J
  obtain @⟨@⟨@⟨⟨τ⟩, _⟩, _⟩, _⟩ := I
  obtain rfl : σ = τ := funext e'
  rfl

end Supplements.AGS
