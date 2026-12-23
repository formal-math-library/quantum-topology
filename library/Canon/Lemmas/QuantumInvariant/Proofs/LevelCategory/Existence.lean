/-
The category of a simple Lie algebra at a level exists for every lattice of weights and is
pre-modular.
-/
import Canon.Lemmas.QuantumGroup.LevelParameter
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.SubcategoryModular
import Canon.Lemmas.Tilting.LowRank.FrobeniusPerron
import Canon.Lemmas.Tilting.LowRank.Modular
import Canon.Published3.QuantumGroup.LevelCategory

/-!
# Existence of the category at a level

Let `Λ` be a lattice of weights that contains the roots of a simple Lie algebra.  In the category of
its quantum group at a level the objects with weights in `Λ` form a pre-modular subcategory.  This
is the category at that level with weights in `Λ`, and every other one is equivalent to it.

## Main results

* `Published3.exists_isLevelCategory`: the category exists.
* `Published3.IsLevelCategory.isPremodular`: it is a pre-modular category.
-/

open CategoryTheory MonoidalCategory QuantumGroup Tilting TensorCat

universe v u w

namespace Published3

variable {I : Type w} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}
  {Λ : AddSubgroup (I → ℤ)}

/-- The category of the quantum group of a simple Lie algebra at a level is a fusion category. -/
theorem isFusion_quantumGroupCategory (hC : C.IsSimple) (k : ℕ) :
    IsFusion ℂ (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) :=
  (quantumGroupCategory.isFusion_of_eq_exp C hC (Nat.le_add_left _ k)
    ((C.levelRMatrixRoot_val k).trans (by push_cast; rfl))).1

/-- The objects of the category of the quantum group at a level with weights in a lattice that
contains the roots contain the unit object and are closed under tensor products, direct sums and
retracts. -/
theorem isThickMonoidal_hasWeightsIn (hC : C.IsSimple) (k : ℕ) (hΛ : ∀ i, C.simpleRoot i ∈ Λ) :
    IsThickMonoidal (hasWeightsIn C k Λ) := by
  have hk : C.dualCoxeterNumber ≤ k + C.dualCoxeterNumber := Nat.le_add_left _ k
  have hord := (orderOf_of_eq_exp C hC hk
    ((C.levelRMatrixRoot_val k).trans (by push_cast; rfl))).2
  exact quantumGroupCategory.isThickMonoidal_of_forall_iff hC
    (fun hn => absurd (hord ▸ Dvd.intro _ rfl) hn)
    (fun _ => by rwa [hord, Nat.mul_div_cancel_left _ hC.lacingNumber_pos]) hΛ fun _ => Iff.rfl

/-- **The category of a simple Lie algebra at a level exists**, for every lattice of weights that
contains the roots. -/
theorem exists_isLevelCategory (hC : C.IsSimple) (k : ℕ) (hΛ : ∀ i, C.simpleRoot i ∈ Λ) :
    ∃ (𝒞 : Type (max 1 w)) (_ : Category.{0} 𝒞) (_ : Preadditive 𝒞) (_ : Linear ℂ 𝒞)
      (_ : MonoidalCategory 𝒞) (_ : BraidedCategory 𝒞) (_ : RightRigidCategory 𝒞)
      (θ : 𝟭 𝒞 ≅ 𝟭 𝒞), IsLevelCategory C k Λ θ := by
  obtain ⟨b, r, θ, hθ, -⟩ :=
    quantumGroupCategory.exists_isRMatrixRibbon_isRibbon C hC.1 (C.levelRMatrixRoot k)
  have := isThickMonoidal_hasWeightsIn hC k hΛ
  have := isFusion_quantumGroupCategory hC k
  refine ⟨(hasWeightsIn C k Λ).FullSubcategory, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, (hasWeightsIn C k Λ).rightRigidFullSubcategory fun X hX =>
      IsThickMonoidal.prop_rightDual ℂ (hasWeightsIn C k Λ) hX, restrictTwist _ θ, hC, hΛ, b, θ,
    (hasWeightsIn C k Λ).ι, inferInstance, inferInstance, hθ, inferInstance, inferInstance,
    inferInstance, fun X => rfl, ?_⟩
  ext Y
  exact ⟨fun ⟨X, ⟨e⟩⟩ => (hasWeightsIn C k Λ).prop_of_iso e X.property,
    fun h => ⟨⟨Y, h⟩, ⟨Iso.refl Y⟩⟩⟩

variable {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalCategory 𝒞]
  [BraidedCategory 𝒞] [RightRigidCategory 𝒞] {θ : 𝟭 𝒞 ≅ 𝟭 𝒞}

/-- **The category of a simple Lie algebra at a level is pre-modular.** -/
theorem IsLevelCategory.isPremodular (h : IsLevelCategory C k Λ θ) : IsPremodular ℂ θ := by
  obtain ⟨hC, hΛ, b, Θ, F, hFb, _, hΘ, _, _, _, hθ, he⟩ := h
  have := isThickMonoidal_hasWeightsIn hC k hΛ
  have hfus := isFusion_quantumGroupCategory hC k
  obtain ⟨r, hrib⟩ := hΘ.exists_isRibbon
  set P := hasWeightsIn C k Λ
  have hd : ∀ X, P X → P Xᘁ := fun X hX => IsThickMonoidal.prop_rightDual ℂ P hX
  let _ := P.rightRigidFullSubcategory hd
  have hF : ∀ X, P (F.obj X) := fun X => he.le _ (F.obj_mem_essImage X)
  let _ : (P.lift F hF).Monoidal := liftMonoidal P F hF
  let _ : (P.lift F hF).Braided :=
    { braided := fun X Y => P.ι.map_injective (Functor.Braided.braided (F := F) X Y) }
  have : (P.lift F hF).Faithful :=
    ⟨fun {X Y} f g hfg => F.map_injective (congrArg (fun m => m.hom) hfg)⟩
  have : (P.lift F hF).Full := ⟨fun {X Y} f => ⟨F.preimage f.hom, by ext; simp⟩⟩
  have : (P.lift F hF).EssSurj := ⟨fun X => by
    obtain ⟨Y, ⟨e⟩⟩ : F.essImage X.obj := he.ge _ X.property
    exact ⟨Y, ⟨P.isoMk e⟩⟩⟩
  have : (P.lift F hF).IsEquivalence := { }
  have : (P.lift F hF).Additive := ⟨fun {X Y f g} => by ext; simp; rfl⟩
  have : (P.lift F hF).Linear ℂ := ⟨fun {X Y} f r => by ext; simp; rfl⟩
  exact (isPremodular_iff_of_preservesTwist ℂ (P.lift F hF) (θ' := restrictTwist P Θ)
    fun X => P.ι.map_injective (hθ X)).2 (isPremodular_restrictTwist ℂ Θ P hd ⟨hfus, hrib⟩)

end Published3
