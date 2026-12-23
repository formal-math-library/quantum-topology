/-
When a monoidal category is the direct sum of realised categories.
-/
import Canon.Lemmas.Published5.FamilyFinite
import Canon.Lemmas.Published5.RealisationUnit

/-!
# Realisations that are equivalences

Let the realised categories be full subcategories of `D` with no morphisms between different ones,
such that every object of `D` is a direct sum of objects of them. Then `X ↦ ⨁ X g` is an
equivalence.

* `Published5.FamilyTensor.Realisation.isEquivalence_sum`.
-/

noncomputable section

namespace Published5

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe t v u v' u'

namespace FamilyTensor.Realisation

variable {G : Type t} [Monoid G] [Finite G] {M : G → Type u} [∀ g, Category.{v} (M g)]
  [∀ g, Preadditive (M g)] [∀ g, HasFiniteBiproducts (M g)] {T : FamilyTensor M} {D : Type u'}
  [Category.{v'} D] [Preadditive D] [MonoidalCategory D] [HasFiniteBiproducts D]
  (R : T.Realisation D)

omit [∀ g, HasFiniteBiproducts (M g)] in
theorem faithful_sum [∀ g, (R.functor g).Faithful] : R.sum.Faithful where
  map_injective {X Y φ ψ} h := funext fun g => (R.functor g).map_injective <| by
    have e : R.ι X g ≫ R.sumMap φ = R.ι X g ≫ R.sumMap ψ := congrArg (_ ≫ ·) h
    rwa [ι_sumMap, ι_sumMap, cancel_mono] at e

omit [∀ g, HasFiniteBiproducts (M g)] in
theorem full_sum [∀ g, (R.functor g).Full]
    (h : ∀ {g h : G}, g ≠ h → ∀ (x : M g) (y : M h) (f : (R.functor g).obj x ⟶ (R.functor h).obj y),
      f = 0) : R.sum.Full where
  map_surjective {X Y} f := by
    let f' : R.sumObj X ⟶ R.sumObj Y := f
    let φ : X ⟶ Y := fun g => (R.functor g).preimage (R.ι X g ≫ f' ≫ biproduct.π _ g)
    have e : R.sumMap φ = f' := biproduct.hom_ext' _ _ fun g => biproduct.hom_ext _ _ fun g' => by
      rw [ι_sumMap, Functor.map_preimage, Category.assoc, Category.assoc]
      by_cases p : g = g'
      · subst p
        simp
      · rw [biproduct.ι_π_ne _ p, comp_zero, comp_zero]
        exact (h p _ _ _).symm
    exact ⟨φ, e⟩

attribute [local instance] PiAbelian.preadditive

omit [∀ g, HasFiniteBiproducts (M g)] in
theorem additive_sum : R.sum.Additive where
  map_add {X Y φ ψ} := by
    have e : R.sumMap (φ + ψ) = R.sumMap φ + R.sumMap ψ := biproduct.hom_ext' _ _ fun g => by
      rw [Preadditive.comp_add, ι_sumMap, ι_sumMap, ι_sumMap, ← Preadditive.add_comp,
        ← (R.functor g).map_add]
      rfl
    exact e

section Linear

attribute [local instance] piLinear

omit [∀ g, HasFiniteBiproducts (M g)] in
theorem linear_sum (k : Type*) [Field k] [∀ g, Linear k (M g)] [Linear k D]
    (h : ∀ g, (R.functor g).Linear k) : R.sum.Linear k where
  map_smul {X Y} φ a := by
    have e : R.sumMap (a • φ) = a • R.sumMap φ := biproduct.hom_ext' _ _ fun g => by
      rw [Linear.comp_smul, ι_sumMap, ι_sumMap, ← Linear.smul_comp, ← (R.functor g).map_smul]
      rfl
    exact e

end Linear

/-- Every direct sum of objects of the realised categories is a value of `X ↦ ⨁ X g`. -/
theorem exists_sum {n : ℕ} {d : Fin n → G} {Y : Fin n → D} {b : Bicone Y} (hb : b.IsBilimit)
    (hY : ∀ i, (R.functor (d i)).essImage (Y i)) : R.sum.essImage b.pt := by
  have := R.additive_sum
  have : HasFiniteBiproducts (∀ g, M g) := HasFiniteBiproducts.of_hasFiniteProducts
  have : HasBiproduct Y := ⟨⟨⟨b, hb⟩⟩⟩
  choose x e using hY
  exact ⟨⨁ fun i => (single M (d i)).obj (x i), ⟨R.sum.mapBiproduct _ ≪≫
    biproduct.mapIso (fun i => (R.sumSingle (x i)).symm ≪≫ (e i).some) ≪≫
      (biproduct.uniqueUpToIso Y hb).symm⟩⟩

end FamilyTensor.Realisation

end Published5

end
