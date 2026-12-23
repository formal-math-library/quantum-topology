import Canon.Lemmas.TensorCat.VecG.DualCoend
import Canon.Lemmas.TensorCat.VecG.Ribbon

/-!
# The form of the pairing of the coend in graded vector spaces

For a finite abelian group `G` and an abelian 3-cocycle `ζ = (ω, c)`, the coend of
`VecG k ω` has the basis `e_g`.  The form `e_g ⊗ e_h ↦ pairingScalar ζ g h` on it restricts on
the components to the two evaluations linked by the double braiding.

* `TensorCat.VecG.pairingScalar`, `TensorCat.VecG.coendPairing`: the form.
* `TensorCat.VecG.tensorHom_coendι_comp_coendPairing`: its values on the components.
* `TensorCat.VecG.eq_zero_of_whiskerRight_comp_coendPairing`: it kills no nonzero morphism
  when its matrix has trivial kernel.
-/

universe u

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {G : Type} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The value of the pairing of the coend on the basis vectors of `g` and `h`: the double
braiding scalar `c(g⁻¹, h) c(h, g⁻¹)` times the scalars of the two evaluations and of the
unit constraint. -/
def pairingScalar (g h : G) : kˣ :=
  ζ.1.2 g⁻¹ h * ζ.1.2 h g⁻¹ *
    (evLScalar (mulAbelianCocycles₃.toCocycle ζ) g *
      evLScalar (mulAbelianCocycles₃.toCocycle ζ) h *
        ((mulAbelianCocycles₃.toCocycle ζ).1 1 1 1)⁻¹)

/-- For a trivial associator the value of the pairing is the double braiding scalar. -/
theorem pairingScalar_eq_of_assoc (h1 : ∀ a b c, ζ.1.1 a b c = 1) (g h : G) :
    pairingScalar ζ g h = ζ.1.2 g⁻¹ h * ζ.1.2 h g⁻¹ := by
  simp [pairingScalar, evLScalar, mulAbelianCocycles₃.toCocycle_apply, h1]

private theorem conj_cancel {A : Type*} [CommGroup A] (a b d : A) :
    a * (b⁻¹ * (d * (b * a⁻¹))) = d := by
  rw [mul_left_comm b⁻¹ d, inv_mul_cancel_left, mul_left_comm a d, mul_inv_cancel, mul_one]

/-- The double braiding of `X∨` and `Y` between the identities of `X` and of `Y∨` is
diagonal. -/
theorem whiskerLeft_double_braiding_whiskerRight (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    (α_ X (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ))
        (Y ⊗ (ᘁY : VecG k (mulAbelianCocycles₃.toCocycle ζ)))).hom ≫
      X ◁ (α_ (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ)) Y
        (ᘁY : VecG k (mulAbelianCocycles₃.toCocycle ζ))).inv ≫
      X ◁ (((β_ (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ)) Y).hom ≫
        (β_ Y (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ))).hom) ▷
          (ᘁY : VecG k (mulAbelianCocycles₃.toCocycle ζ))) ≫
      X ◁ (α_ (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ)) Y
        (ᘁY : VecG k (mulAbelianCocycles₃.toCocycle ζ))).hom ≫
      (α_ X (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ))
        (Y ⊗ (ᘁY : VecG k (mulAbelianCocycles₃.toCocycle ζ)))).inv =
    mono (Equiv.refl _) (Obj.DegPreserving.refl _) (fun p : (X.ι × X.ι) × (Y.ι × Y.ι) =>
      ((ζ.1.2 (X.deg p.1.2)⁻¹ (Y.deg p.2.1) * ζ.1.2 (Y.deg p.2.1) (X.deg p.1.2)⁻¹ : kˣ) : k)) := by
  rw [double_braiding_eq, associator_hom_eq, associator_inv_eq, associator_hom_eq,
    associator_inv_eq, mono_whiskerRight, whiskerLeft_mono, whiskerLeft_mono, whiskerLeft_mono,
    mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨⟨x, x'⟩, ⟨y, y'⟩⟩
  change ((mulAbelianCocycles₃.toCocycle ζ).1 (X.deg x) (X.deg x')⁻¹
      (Y.deg y * (Y.deg y')⁻¹) : k) *
    ((((mulAbelianCocycles₃.toCocycle ζ).1 (X.deg x')⁻¹ (Y.deg y) (Y.deg y')⁻¹)⁻¹ : kˣ) *
      (((ζ.1.2 (X.deg x')⁻¹ (Y.deg y) * ζ.1.2 (Y.deg y) (X.deg x')⁻¹ : kˣ) : k) *
        (((mulAbelianCocycles₃.toCocycle ζ).1 (X.deg x')⁻¹ (Y.deg y) (Y.deg y')⁻¹ : k) *
          ((((mulAbelianCocycles₃.toCocycle ζ).1 (X.deg x) (X.deg x')⁻¹
            (Y.deg y * (Y.deg y')⁻¹))⁻¹ : kˣ) : k)))) = _
  simp only [← Units.val_mul]
  rw [conj_cancel]

/-- The two evaluations of `X` and `Y` linked by the double braiding. -/
def linkedEvaluation (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    (X ⊗ (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ))) ⊗
        (Y ⊗ (ᘁY : VecG k (mulAbelianCocycles₃.toCocycle ζ))) ⟶
      𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) :=
  (α_ X (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ))
      (Y ⊗ (ᘁY : VecG k (mulAbelianCocycles₃.toCocycle ζ)))).hom ≫
    X ◁ (α_ (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ)) Y
      (ᘁY : VecG k (mulAbelianCocycles₃.toCocycle ζ))).inv ≫
    X ◁ (((β_ (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ)) Y).hom ≫
      (β_ Y (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ))).hom) ▷
        (ᘁY : VecG k (mulAbelianCocycles₃.toCocycle ζ))) ≫
    X ◁ (α_ (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ)) Y
      (ᘁY : VecG k (mulAbelianCocycles₃.toCocycle ζ))).hom ≫
    (α_ X (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ))
      (Y ⊗ (ᘁY : VecG k (mulAbelianCocycles₃.toCocycle ζ)))).inv ≫
    (ε_ (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ)) X ⊗ₘ
      ε_ (ᘁY : VecG k (mulAbelianCocycles₃.toCocycle ζ)) Y) ≫
        (λ_ (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)))).hom

theorem linkedEvaluation_eq (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    linkedEvaluation ζ X Y =
      mono (X := (X ⊗ (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ))) ⊗
          (Y ⊗ (ᘁY : VecG k (mulAbelianCocycles₃.toCocycle ζ))))
        (Y := (X ⊗ (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ))) ⊗
          (Y ⊗ (ᘁY : VecG k (mulAbelianCocycles₃.toCocycle ζ))))
        (Equiv.refl _) (Obj.DegPreserving.refl _) (fun p : (X.ι × X.ι) × (Y.ι × Y.ι) =>
        ((ζ.1.2 (X.deg p.1.2)⁻¹ (Y.deg p.2.1) * ζ.1.2 (Y.deg p.2.1) (X.deg p.1.2)⁻¹ : kˣ) : k)) ≫
      (ε_ (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ)) X ⊗ₘ
        ε_ (ᘁY : VecG k (mulAbelianCocycles₃.toCocycle ζ)) Y) ≫
          (λ_ (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)))).hom := by
  rw [← whiskerLeft_double_braiding_whiskerRight]
  simp only [linkedEvaluation, Category.assoc]

/-- The entries of the linked evaluations: `a ⊗ a* ⊗ b ⊗ b*` goes to the value of the form at
the degrees of `a` and `b`, and the other basis vectors go to zero. -/
theorem mat_linkedEvaluation (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ))
    (p : (X.ι × X.ι) × (Y.ι × Y.ι)) (u : PUnit) :
    mat (linkedEvaluation ζ X Y) p u =
      if p.1.1 = p.1.2 ∧ p.2.1 = p.2.2 then (pairingScalar ζ (X.deg p.1.1) (Y.deg p.2.1) : k)
      else 0 := by
  obtain ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ := p
  rw [linkedEvaluation_eq, mat_mono_comp, leftUnitor_hom_eq, mat_comp_mono, mat_tensorHom]
  change ((ζ.1.2 (X.deg x')⁻¹ (Y.deg y) * ζ.1.2 (Y.deg y) (X.deg x')⁻¹ : kˣ) : k) *
    (mat (evL X) (x, x') PUnit.unit * mat (evL Y) (y, y') PUnit.unit *
      ((((mulAbelianCocycles₃.toCocycle ζ).1 1 1 1)⁻¹ : kˣ) : k)) = _
  rw [mat_evL, mat_evL]
  by_cases hx : x = x'
  · by_cases hy : y = y'
    · subst hx hy
      simp only [and_self, if_true, pairingScalar, Units.val_mul]
    · simp [hy]
  · simp [hx]

variable [Fintype G] [DecidableEq G]

/-- The pairing of the coend of graded vector spaces: the basis vector `e_g ⊗ e_h` goes to
`pairingScalar ζ g h`. -/
def coendPairing :
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗ coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶
      𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) :=
  ofMat (Matrix.of fun (p : G × G) (_ : PUnit) => (pairingScalar ζ p.1 p.2 : k))
    (fun _ _ h => absurd (mul_one (1 : G)) h)

theorem mat_coendPairing (p : G × G) (u : PUnit) :
    mat (coendPairing ζ) p u = (pairingScalar ζ p.1 p.2 : k) := rfl

/-- The form restricts on the components to the linked evaluations. -/
theorem tensorHom_coendι_comp_coendPairing
    (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    (coendι X ⊗ₘ coendι Y) ≫ coendPairing ζ = linkedEvaluation ζ X Y := by
  apply hom_ext
  rintro ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ u
  rw [mat_linkedEvaluation, mat_comp_apply]
  change ∑ q : G × G, _ = _
  rw [Finset.sum_eq_single (X.deg x, Y.deg y)]
  · rw [mat_tensorHom, mat_coendι, mat_coendι, mat_coendPairing]
    by_cases hx : x = x'
    · by_cases hy : y = y'
      · simp [hx, hy]
      · simp [hy]
    · simp [hx]
  · rintro ⟨g, h⟩ _ hq
    rw [mat_tensorHom, mat_coendι, mat_coendι]
    by_cases h1 : x = x' ∧ X.deg x = g
    · by_cases h2 : y = y' ∧ Y.deg y = h
      · exact absurd (by rw [h1.2, h2.2]) hq
      · simp [h2]
    · simp [h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The entries of `j ⊗ F` followed by the pairing of the coend `F`. -/
theorem mat_whiskerRight_comp_coendPairing {K : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    (j : K ⟶ coendObj k (mulAbelianCocycles₃.toCocycle ζ)) (a : K.ι) (h : G) (u : PUnit) :
    mat (j ▷ coendObj k (mulAbelianCocycles₃.toCocycle ζ) ≫ coendPairing ζ) (a, h) u =
      ∑ g : G, mat j a g * (pairingScalar ζ g h : k) := by
  rw [mat_comp_apply]
  change ∑ q : G × G, _ = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single h]
  · rw [mat_whiskerRight, if_pos rfl, mat_coendPairing]
  · intro h' _ hh'
    rw [mat_whiskerRight, if_neg (Ne.symm hh'), zero_mul]
  · intro hh
    exact absurd (Finset.mem_univ _) hh

/-- When the matrix of the pairing has trivial kernel, a morphism to the coend that the
pairing kills in the first variable is zero. -/
theorem eq_zero_of_whiskerRight_comp_coendPairing
    (hnd : ∀ v : G → k, (∀ h, ∑ g : G, v g * (pairingScalar ζ g h : k) = 0) → v = 0)
    {K : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    (j : K ⟶ coendObj k (mulAbelianCocycles₃.toCocycle ζ))
    (hj : j ▷ coendObj k (mulAbelianCocycles₃.toCocycle ζ) ≫ coendPairing ζ = 0) : j = 0 := by
  apply hom_ext
  intro a g
  have h := hnd (fun g => mat j a g) fun h => by
    rw [← mat_whiskerRight_comp_coendPairing ζ j a h PUnit.unit, hj]
    rfl
  exact congrFun h g

end VecG

end TensorCat
