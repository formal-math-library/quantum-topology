/-
Linked evaluations for the right duals in graded vector spaces.
-/
import Canon.Lemmas.TensorCat.VecG.CoendPairingForm

/-!
# Linked evaluations of `X* ⊗ X` in graded vector spaces

* `TensorCat.VecG.mat_rightLinkedEvaluation_of_diagonal`: any diagonal linking morphism.
* `TensorCat.VecG.mat_rightLinkedEvaluation`: the entries of
  `(ev_X ⊗ ev_Y) ∘ (X* ⊗ (c_{Y*,X} ∘ c_{X,Y*}) ⊗ Y)`.
-/

universe u

open CategoryTheory MonoidalCategory groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {G : Type} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The entries of the two evaluations of `X* ⊗ X` and `Y* ⊗ Y` linked by an endomorphism of
`X ⊗ Y*` that is diagonal with the scalars `s`. -/
theorem mat_rightLinkedEvaluation_of_diagonal (X Y : VecG k (toCocycle ζ))
    (m : X ⊗ (Yᘁ : VecG k (toCocycle ζ)) ⟶ X ⊗ (Yᘁ : VecG k (toCocycle ζ))) (s : G → G → kˣ)
    (hm : m = mono (Equiv.refl (X.ι × Y.ι))
      (Obj.DegPreserving.refl (X ⊗ (Yᘁ : VecG k (toCocycle ζ))))
      (fun p : X.ι × Y.ι => (s (X.deg p.1) (Y.deg p.2) : k)))
    (p : (X.ι × X.ι) × (Y.ι × Y.ι)) (u : PUnit) :
    mat ((α_ (Xᘁ : VecG k (toCocycle ζ)) X ((Yᘁ : VecG k (toCocycle ζ)) ⊗ Y)).hom ≫
        (Xᘁ : VecG k (toCocycle ζ)) ◁ ((α_ X (Yᘁ : VecG k (toCocycle ζ)) Y).inv ≫ m ▷ Y ≫
          (α_ X (Yᘁ : VecG k (toCocycle ζ)) Y).hom) ≫
        (α_ (Xᘁ : VecG k (toCocycle ζ)) X ((Yᘁ : VecG k (toCocycle ζ)) ⊗ Y)).inv ≫
          (ε_ X (Xᘁ : VecG k (toCocycle ζ)) ⊗ₘ ε_ Y (Yᘁ : VecG k (toCocycle ζ))) ≫
            (λ_ (𝟙_ (VecG k (toCocycle ζ)))).hom) p u =
      if p.1.1 = p.1.2 ∧ p.2.1 = p.2.2 then
        ((s (X.deg p.1.1) (Y.deg p.2.1) *
          (evScalar (toCocycle ζ) (X.deg p.1.1) * evScalar (toCocycle ζ) (Y.deg p.2.1) *
            ((toCocycle ζ).1 1 1 1)⁻¹) : kˣ) : k)
      else 0 := by
  obtain ⟨⟨x', x⟩, ⟨y', y⟩⟩ := p
  have hmid : (α_ (Xᘁ : VecG k (toCocycle ζ)) X ((Yᘁ : VecG k (toCocycle ζ)) ⊗ Y)).hom ≫
        (Xᘁ : VecG k (toCocycle ζ)) ◁ ((α_ X (Yᘁ : VecG k (toCocycle ζ)) Y).inv ≫ m ▷ Y ≫
          (α_ X (Yᘁ : VecG k (toCocycle ζ)) Y).hom) ≫
        (α_ (Xᘁ : VecG k (toCocycle ζ)) X ((Yᘁ : VecG k (toCocycle ζ)) ⊗ Y)).inv =
      mono (Equiv.refl _) (Obj.DegPreserving.refl _) (fun p : (X.ι × X.ι) × (Y.ι × Y.ι) =>
        (s (X.deg p.1.2) (Y.deg p.2.1) : k)) := by
    rw [hm, associator_hom_eq, associator_inv_eq, associator_hom_eq, associator_inv_eq,
      mono_whiskerRight, mono_comp_mono, mono_comp_mono, whiskerLeft_mono, mono_comp_mono,
      mono_comp_mono]
    refine mono_congr (fun _ => rfl) ?_
    rintro ⟨⟨a', a⟩, ⟨b', b⟩⟩
    have key : ∀ A B D : kˣ, (A : k) * ((((B⁻¹ : kˣ) : k) * ((D : k) * (B : k))) *
        ((A⁻¹ : kˣ) : k)) = (D : k) := fun A B D => by
      simp only [← Units.val_mul]
      rw [mul_comm D B, inv_mul_cancel_left, mul_left_comm, mul_inv_cancel, mul_one]
    exact key
      ((toCocycle ζ).1 (X.deg a')⁻¹ (X.deg a) ((Y.deg b')⁻¹ * Y.deg b))
      ((toCocycle ζ).1 (X.deg a) (Y.deg b')⁻¹ (Y.deg b))
      (s (X.deg a) (Y.deg b'))
  rw [← Category.assoc ((Xᘁ : VecG k (toCocycle ζ)) ◁ _) _ _,
    ← Category.assoc (α_ _ _ _).hom, hmid, mat_mono_comp, leftUnitor_hom_eq, mat_comp_mono,
    mat_tensorHom]
  change (s (X.deg x) (Y.deg y') : k) *
    (mat (ev X) (x', x) PUnit.unit * mat (ev Y) (y', y) PUnit.unit *
      ((((toCocycle ζ).1 1 1 1)⁻¹ : kˣ) : k)) = _
  rw [mat_ev, mat_ev]
  by_cases hx : x' = x
  · by_cases hy : y' = y
    · subst hx hy
      simp only [and_self, if_true, Units.val_mul]
    · simp [hy]
  · simp [hx]

/-- The entries of the two evaluations of `X* ⊗ X` and `Y* ⊗ Y` linked by the double braiding
of `X` and `Y*`: `c(g, h⁻¹) c(h⁻¹, g)` times the scalars of the two evaluations and of the unit
constraint, on diagonal basis vectors of degrees `g` and `h`. -/
theorem mat_rightLinkedEvaluation (X Y : VecG k (toCocycle ζ))
    (p : (X.ι × X.ι) × (Y.ι × Y.ι)) (u : PUnit) :
    mat ((α_ (Xᘁ : VecG k (toCocycle ζ)) X ((Yᘁ : VecG k (toCocycle ζ)) ⊗ Y)).hom ≫
        (Xᘁ : VecG k (toCocycle ζ)) ◁ ((α_ X (Yᘁ : VecG k (toCocycle ζ)) Y).inv ≫
          ((β_ X (Yᘁ : VecG k (toCocycle ζ))).hom ≫
            (β_ (Yᘁ : VecG k (toCocycle ζ)) X).hom) ▷ Y ≫
          (α_ X (Yᘁ : VecG k (toCocycle ζ)) Y).hom) ≫
        (α_ (Xᘁ : VecG k (toCocycle ζ)) X ((Yᘁ : VecG k (toCocycle ζ)) ⊗ Y)).inv ≫
          (ε_ X (Xᘁ : VecG k (toCocycle ζ)) ⊗ₘ ε_ Y (Yᘁ : VecG k (toCocycle ζ))) ≫
            (λ_ (𝟙_ (VecG k (toCocycle ζ)))).hom) p u =
      if p.1.1 = p.1.2 ∧ p.2.1 = p.2.2 then
        ((ζ.1.2 (X.deg p.1.1) (Y.deg p.2.1)⁻¹ * ζ.1.2 (Y.deg p.2.1)⁻¹ (X.deg p.1.1) *
          (evScalar (toCocycle ζ) (X.deg p.1.1) * evScalar (toCocycle ζ) (Y.deg p.2.1) *
            ((toCocycle ζ).1 1 1 1)⁻¹) : kˣ) : k)
      else 0 :=
  mat_rightLinkedEvaluation_of_diagonal ζ X Y _
    (fun g h => ζ.1.2 g h⁻¹ * ζ.1.2 h⁻¹ g)
    (double_braiding_eq X (Yᘁ : VecG k (toCocycle ζ))) p u

end VecG

end TensorCat
