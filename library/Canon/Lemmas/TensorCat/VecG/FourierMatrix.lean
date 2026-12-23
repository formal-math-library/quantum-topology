import Canon.Lemmas.TensorCat.VecG.CoendHopfMap

/-!
# The Fourier transforms of the coend of graded vector spaces

For a morphism `b = ∑ b_x e_x` to the coend, the composite of `F ⊗ b`, the monodromy and the
counit sends `e_g` to `∑ b_x P(g, x) e_x`, with the inverse values of the pairing for the inverse
monodromy; an additive monoidal functor carries the composite to that of the image.

* `TensorCat.VecG.fourier`: the composite.
* `TensorCat.VecG.mat_fourier`: its entries.
* `TensorCat.VecG.fourier_map`, `TensorCat.VecG.scalar_map`: the composites in the image.
-/

open CategoryTheory MonoidalCategory Limits groupCohomology

namespace TensorCat

namespace VecG

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ζ : mulAbelianCocycles₃ G kˣ} (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1)
  {D : Type*} [Category D] [MonoidalCategory D]
  (Φ : VecG k (mulAbelianCocycles₃.toCocycle ζ) ⥤ D) [Φ.Monoidal]

/-- The composite of `F ⊗ b`, an endomorphism of `F ⊗ F` and the counit in the first factor. -/
noncomputable def fourier
    (t : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗
        coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶
      coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗ coendObj k (mulAbelianCocycles₃.toCocycle ζ))
    (b : 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ⟶
      coendObj k (mulAbelianCocycles₃.toCocycle ζ)) :
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶ coendObj k (mulAbelianCocycles₃.toCocycle ζ) :=
  (ρ_ _).inv ≫ _ ◁ b ≫ t ≫ coendCounit k ζ ▷ _ ≫ (λ_ _).hom

include h1 in
/-- The entries of `fourier` for a diagonal endomorphism. -/
theorem mat_fourier (u : G → G → kˣ)
    (b : 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ⟶
      coendObj k (mulAbelianCocycles₃.toCocycle ζ)) (g x : G) :
    mat (fourier (mono (Equiv.refl (G × G)) (Obj.DegPreserving.refl _)
        (fun p : G × G => (u p.1 p.2 : k))) b) g x =
      mat b PUnit.unit x * (u g x : k) := by
  rw [fourier, rightUnitor_inv_eq, mat_mono_comp]
  simp only [h1, inv_one, Units.val_one, one_mul]
  rw [mat_comp_apply]
  change ∑ q : G × G, _ = _
  rw [leftUnitor_hom_eq, Finset.sum_eq_single (g, x)]
  · rw [mat_whiskerLeft, mat_mono_comp, mat_comp_mono, mat_whiskerRight]
    simp only [h1, inv_one, Units.val_one, mul_one]
    change (if g = g then mat b PUnit.unit x else 0) *
      ((u g x : k) * (if x = x then mat (coendCounit k ζ) g PUnit.unit else 0)) = _
    rw [if_pos rfl, if_pos rfl, mat_coendSum, mul_one]
  · rintro ⟨a, y⟩ _ hq
    rw [mat_whiskerLeft]
    change (if g = a then mat b PUnit.unit y else 0) * _ = 0
    by_cases ha : g = a
    · rw [mat_mono_comp, mat_comp_mono, mat_whiskerRight]
      change _ * (_ * ((if y = x then _ else 0) * _)) = 0
      rw [if_neg (show y ≠ x from fun hy => hq (by rw [ha, hy])), zero_mul, mul_zero, mul_zero]
    · rw [if_neg ha, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The composite in the image is the image of the composite. -/
theorem fourier_map
    (t : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗
        coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶
      coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗ coendObj k (mulAbelianCocycles₃.toCocycle ζ))
    (b : 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ⟶
      coendObj k (mulAbelianCocycles₃.toCocycle ζ)) :
    (ρ_ _).inv ≫ Φ.obj _ ◁ (Functor.LaxMonoidal.ε Φ ≫ Φ.map b) ≫ onTensor Φ t ≫
        (Φ.map (coendCounit k ζ) ≫ Functor.OplaxMonoidal.η Φ) ▷ Φ.obj _ ≫ (λ_ _).hom =
      Φ.map (fourier t b) := by
  simp only [fourier, onTensor, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_right_assoc, Functor.LaxMonoidal.right_unitality_inv_assoc,
    Functor.OplaxMonoidal.δ_natural_left_assoc, Functor.OplaxMonoidal.left_unitality_hom,
    ← Φ.map_comp, ← Φ.map_comp, ← Φ.map_comp, ← Φ.map_comp]

include h1 in
/-- A scalar of the unit object, tensored with the target, multiplies. -/
theorem scalar_map (a : k) {A B : VecG k (mulAbelianCocycles₃.toCocycle ζ)} (T : A ⟶ B) :
    Φ.map T ≫ (λ_ (Φ.obj B)).inv ≫ (Functor.LaxMonoidal.ε Φ ≫ Φ.map (a • 𝟙 (𝟙_ _)) ≫
        Functor.OplaxMonoidal.η Φ) ▷ Φ.obj B ≫ (λ_ (Φ.obj B)).hom =
      Φ.map (a • T) := by
  have h : (Functor.LaxMonoidal.ε Φ ≫ Φ.map (a • 𝟙 (𝟙_ _)) ≫ Functor.OplaxMonoidal.η Φ) ▷
      Φ.obj B ≫ (λ_ (Φ.obj B)).hom = Functor.LaxMonoidal.ε Φ ▷ Φ.obj B ≫
        Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map ((a • 𝟙 _) ▷ B ≫ (λ_ B).hom) := by
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]
    congr 1
    rw [Φ.map_comp, ← Functor.LaxMonoidal.μ_natural_left_assoc,
      ← Functor.OplaxMonoidal.left_unitality_hom, Functor.Monoidal.μ_δ_assoc]
  rw [h, Functor.LaxMonoidal.left_unitality_inv_assoc, ← Φ.map_comp, ← Φ.map_comp]
  refine congrArg Φ.map (hom_ext fun i j => ?_)
  rw [mat_comp_apply, mat_smul_apply, Finset.sum_eq_single j]
  · rw [leftUnitor_inv_eq, leftUnitor_hom_eq, mat_mono_comp, mat_comp_mono, mat_whiskerRight]
    simp only [h1, inv_one, Units.val_one, one_mul, mul_one]
    rw [mat_smul_apply, if_pos trivial, mat_id_apply_self, mul_one, mul_comm]
  · intro q _ hq
    rw [leftUnitor_inv_eq, leftUnitor_hom_eq, mat_mono_comp, mat_comp_mono, mat_whiskerRight]
    change _ * (_ * ((if q = j then _ else 0) * _)) = 0
    rw [if_neg hq, zero_mul, mul_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end VecG

end TensorCat
