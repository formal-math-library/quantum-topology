/-
The unit functor from the pointed category of the trivial group to the centre of vector spaces.
-/
import Canon.Lemmas.Center.Biproduct
import Canon.Lemmas.TensorCat.UnitTwistFunctor
import Canon.TensorCat.DrinfeldCenter.Embedding
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The unit functor to the centre of vector spaces

The functor of two variables from the trivially braided pointed category of the trivial group
over `ℚ` to the centre of the category of rational vector spaces, with value the unit object.
It is bijective on tensor products of morphism spaces, but a centre object on an
infinite-dimensional space is not a finite sum of its values.

* `TensorCat.UnitModules.functor`, `TensorCat.UnitModules.monoidal`: the functor.
* `TensorCat.UnitModules.exists_homEquiv`: bijectivity on morphism spaces.
* `TensorCat.UnitModules.not_exists_biproduct`: the values do not generate under finite sums.
-/

noncomputable section

namespace TensorCat.UnitModules

open CategoryTheory MonoidalCategory TensorProduct Functor.LaxMonoidal

/-- The trivially braided pointed category of the trivial group over the rationals. -/
abbrev Line := Pointed (Pointed.trivialBichar PUnit ℚ)

/-- The centre of rational vector spaces. -/
abbrev Centre := DrinfeldCenter (ModuleCat.{0} ℚ)

/-- The functor with value the unit object. -/
def functor : Line × Line ⥤ Centre where
  obj _ := 𝟙_ Centre
  map f := (Pointed.scalar f.1 * Pointed.scalar f.2) • 𝟙 (𝟙_ Centre)
  map_id x := by
    change ((1 : ℚ) * 1) • 𝟙 (𝟙_ Centre) = 𝟙 _
    rw [one_mul, one_smul]
  map_comp f g := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
    congr 1
    change Pointed.scalar (f.1 ≫ g.1) * Pointed.scalar (f.2 ≫ g.2) = _
    simp only [Pointed.scalar_comp]
    ring

/-- The monoidal structure by the unitor of the unit object. -/
@[instance_reducible]
def monoidal : functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ Centre)
      μIso_hom_natural_left := fun {x y} f z => by
        change ((Pointed.scalar f.1 * Pointed.scalar f.2) • 𝟙 (𝟙_ Centre)) ▷ 𝟙_ Centre ≫
          (λ_ (𝟙_ Centre)).hom = (λ_ (𝟙_ Centre)).hom ≫
            ((Pointed.scalar f.1 * Pointed.scalar f.2) • 𝟙 (𝟙_ Centre))
        simp
      μIso_hom_natural_right := fun {x y} z f => by
        change 𝟙_ Centre ◁ ((Pointed.scalar f.1 * Pointed.scalar f.2) • 𝟙 (𝟙_ Centre)) ≫
          (λ_ (𝟙_ Centre)).hom = (λ_ (𝟙_ Centre)).hom ≫
            ((Pointed.scalar f.1 * Pointed.scalar f.2) • 𝟙 (𝟙_ Centre))
        simp
      associativity := fun x y z => by
        change (λ_ (𝟙_ Centre)).hom ▷ 𝟙_ Centre ≫ (λ_ (𝟙_ Centre)).hom ≫
            ((1 * 1 : ℚ) • 𝟙 (𝟙_ Centre)) =
          (α_ (𝟙_ Centre) (𝟙_ Centre) (𝟙_ Centre)).hom ≫ 𝟙_ Centre ◁ (λ_ (𝟙_ Centre)).hom ≫
            (λ_ (𝟙_ Centre)).hom
        simp
        monoidal_coherence
      left_unitality := fun x => by
        change (λ_ (𝟙_ Centre)).hom = 𝟙 (𝟙_ Centre) ▷ 𝟙_ Centre ≫ (λ_ (𝟙_ Centre)).hom ≫
          ((1 * 1 : ℚ) • 𝟙 (𝟙_ Centre))
        simp
      right_unitality := fun x => by
        change (ρ_ (𝟙_ Centre)).hom = 𝟙_ Centre ◁ 𝟙 (𝟙_ Centre) ≫ (λ_ (𝟙_ Centre)).hom ≫
          ((1 * 1 : ℚ) • 𝟙 (𝟙_ Centre))
        simp [unitors_equal] }

/-- The functor is braided. -/
theorem isProdBraided_reverse :
    @IsProdBraided Line _ _ (reverseBraiding _) Line _ _ _ Centre _ _ _ functor monoidal :=
  fun X X' Y Y' => by
    change (λ_ (𝟙_ Centre)).hom ≫ (((((1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) * ((1 : ℚˣ) : ℚ)) • 𝟙 (𝟙_ Centre)) =
      (β_ (𝟙_ Centre) (𝟙_ Centre)).hom ≫ (λ_ (𝟙_ Centre)).hom
    simp [unitors_equal, unitors_inv_equal]

/-- The functor is additive in the first variable. -/
theorem additive_left (y : Line) : (Prod.sectL Line y ⋙ functor).Additive :=
  ⟨fun {_ _ f g} => by
    change ((Pointed.scalar f + Pointed.scalar g) * 1) • 𝟙 (𝟙_ Centre) =
      (Pointed.scalar f * 1) • 𝟙 (𝟙_ Centre) + (Pointed.scalar g * 1) • 𝟙 (𝟙_ Centre)
    rw [add_mul, add_smul]⟩

/-- The functor is additive in the second variable. -/
theorem additive_right (x : Line) : (Prod.sectR x Line ⋙ functor).Additive :=
  ⟨fun {_ _ f g} => by
    change (1 * (Pointed.scalar f + Pointed.scalar g)) • 𝟙 (𝟙_ Centre) =
      (1 * Pointed.scalar f) • 𝟙 (𝟙_ Centre) + (1 * Pointed.scalar g) • 𝟙 (𝟙_ Centre)
    rw [mul_add, add_smul]⟩

/-- The functor is linear in the first variable. -/
theorem linear_left (y : Line) : (Prod.sectL Line y ⋙ functor).Linear ℚ :=
  { map_smul := fun f r => by
      change ((r * Pointed.scalar f) * 1) • 𝟙 (𝟙_ Centre) =
        r • ((Pointed.scalar f * 1) • 𝟙 (𝟙_ Centre))
      rw [smul_smul, mul_assoc] }

/-- The functor is linear in the second variable. -/
theorem linear_right (x : Line) : (Prod.sectR x Line ⋙ functor).Linear ℚ :=
  { map_smul := fun f r => by
      change (1 * (r * Pointed.scalar f)) • 𝟙 (𝟙_ Centre) =
        r • ((1 * Pointed.scalar f) • 𝟙 (𝟙_ Centre))
      rw [smul_smul, one_mul, one_mul] }

/-- The underlying map of an endomorphism of the unit object. -/
def underlying (u : 𝟙_ Centre ⟶ 𝟙_ Centre) : ℚ →ₗ[ℚ] ℚ :=
  ((DrinfeldCenter.forget _).map u).hom

/-- The functor is bijective on tensor products of morphism spaces. -/
theorem exists_homEquiv (X X' Y Y' : Line) :
    ∃ e : ((X ⟶ X') ⊗[ℚ] (Y ⟶ Y')) ≃ₗ[ℚ] (functor.obj (X, Y) ⟶ functor.obj (X', Y')),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[ℚ] g) = functor.map (Prod.mkHom f g) := by
  let f₀ : X ⟶ X' := Pointed.ofScalar 1 (Subsingleton.elim _ _)
  let g₀ : Y ⟶ Y' := Pointed.ofScalar 1 (Subsingleton.elim _ _)
  let L : ((X ⟶ X') ⊗[ℚ] (Y ⟶ Y')) →ₗ[ℚ] (𝟙_ Centre ⟶ 𝟙_ Centre) :=
    TensorProduct.lift (LinearMap.mk₂ ℚ
      (fun f g => (Pointed.scalar f * Pointed.scalar g) • 𝟙 (𝟙_ Centre))
      (fun f f' g => by simp [add_mul, add_smul]) (fun r f g => by simp [smul_smul, mul_assoc])
      (fun f g g' => by simp [mul_add, add_smul])
      (fun r f g => by simp [smul_smul, mul_left_comm]))
  let M : (𝟙_ Centre ⟶ 𝟙_ Centre) →ₗ[ℚ] ((X ⟶ X') ⊗[ℚ] (Y ⟶ Y')) :=
    { toFun := fun u => underlying u 1 • f₀ ⊗ₜ[ℚ] g₀
      map_add' := fun u v => by
        change (underlying u 1 + underlying v 1) • _ = _
        rw [add_smul]
      map_smul' := fun r u => by
        change (r * underlying u 1) • _ = _
        rw [mul_smul]
        rfl }
  have hLM : L ∘ₗ M = LinearMap.id := LinearMap.ext fun u => by
    change L (underlying u 1 • f₀ ⊗ₜ[ℚ] g₀) = u
    rw [map_smul]
    change underlying u 1 • ((1 * 1 : ℚ) • 𝟙 (𝟙_ Centre)) = u
    rw [one_mul, one_smul]
    apply DrinfeldCenter.hom_ext
    apply ModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    change underlying u 1 * 1 = underlying u 1
    rw [mul_one]
  have hML : M ∘ₗ L = LinearMap.id := TensorProduct.ext' fun f g => by
    change ((Pointed.scalar f * Pointed.scalar g) * 1) • f₀ ⊗ₜ[ℚ] g₀ = f ⊗ₜ[ℚ] g
    have hf : f = Pointed.scalar f • f₀ := Pointed.hom_ext (by simp [f₀])
    have hg : g = Pointed.scalar g • g₀ := Pointed.hom_ext (by simp [g₀])
    conv_rhs => rw [hf, hg, TensorProduct.smul_tmul_smul]
    rw [mul_one]
  exact ⟨LinearEquiv.ofLinearMap L M hLM hML, fun f g => rfl⟩

/-- The vector space of finitely supported sequences with its symmetric half-braiding. -/
def sequences : Centre := (DrinfeldCenter.ofBraided _).obj (ModuleCat.of ℚ (ℕ →₀ ℚ))

/-- An infinite-dimensional object of the centre is no finite sum of the values. -/
theorem not_exists_biproduct :
    ¬ ∃ (n : ℕ) (X Y : Fin n → Line) (b : Limits.Bicone fun i => functor.obj (X i, Y i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ sequences) := by
  rintro ⟨n, X, Y, b, ⟨hb⟩, ⟨i⟩⟩
  have htot : ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt := Limits.IsBilimit.total hb
  let p : (j : Fin n) → (ℕ →₀ ℚ) →ₗ[ℚ] ℚ := fun j =>
    ((DrinfeldCenter.forget _).map (i.inv ≫ b.π j)).hom
  let q : (j : Fin n) → ℚ →ₗ[ℚ] (ℕ →₀ ℚ) := fun j =>
    ((DrinfeldCenter.forget _).map (b.ι j ≫ i.hom)).hom
  have key : ∀ v, ∑ j, q j (p j v) = v := by
    intro v
    have h : ∑ j, (i.inv ≫ b.π j) ≫ (b.ι j ≫ i.hom) = 𝟙 sequences := by
      have h1 := congrArg (fun m => i.inv ≫ m ≫ i.hom) htot
      simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h1
    have h2 := congrArg (fun m : sequences ⟶ sequences =>
      ((DrinfeldCenter.forget (ModuleCat.{0} ℚ)).map m).hom v) h
    have := DrinfeldCenter.forget_additive (C := ModuleCat.{0} ℚ)
    rw [Functor.map_sum, ModuleCat.hom_sum, CategoryTheory.Functor.map_id] at h2
    erw [LinearMap.sum_apply] at h2
    exact h2
  have hfin : Module.Finite ℚ (ℕ →₀ ℚ) :=
    Module.Finite.of_surjective (LinearMap.lsum ℚ (fun _ : Fin n => ℚ) ℚ q)
      fun v => ⟨fun j => p j v, by simpa [LinearMap.lsum_apply] using key v⟩
  exact absurd hfin (by
    intro h
    have : Finite ℕ := Module.Finite.finite_basis (R := ℚ) Finsupp.basisSingleOne
    exact not_finite ℕ)

end TensorCat.UnitModules
