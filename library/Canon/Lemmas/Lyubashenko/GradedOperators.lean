import Canon.Lemmas.TensorCat.VecG.CoendHopf
import Canon.Lemmas.TensorCat.VecG.CoendHopfMap
import Canon.Lemmas.TensorCat.VecG.CoendPairing
import Canon.Lemmas.TensorCat.VecG.CoendPairingForm

/-!
# Lyubashenko's operators on the coend of graded vector spaces

For an abelian 3-cocycle `ζ = (1, c)` on a finite abelian group, the twist multiplies degree `g`
by `c (g, g)`. On the coend, with basis `e_g`, the induced operators multiply `e_g` by `χ g` and
`e_g ⊗ e_h` by `χ (g⁻¹ h)` for `χ g = c (g, g)`, and `(F ⊗ w) ∘ (Δ Λ ⊗ F)` for
`Λ = ∑ a_g e_g` sends `e_h` to `∑ g, a_g w (g, h) e_g`.

## Main definitions

* `Lyubashenko.Graded.pairTwist ζ`: the operator on `F ⊗ F`.
* `Lyubashenko.Graded.weighted ζ a`: the element `∑ a_g e_g`.

## Main results

* `Lyubashenko.Graded.tensorHom_coendι_comp_pairTwist`: the formula on two legs.
* `Lyubashenko.Graded.mat_handleS`: the matrix of `(F ⊗ w) ∘ (Δ Λ ⊗ F)`.
-/

universe u

open CategoryTheory MonoidalCategory groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

namespace Lyubashenko.Graded

open TensorCat TensorCat.VecG

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  (ζ : mulAbelianCocycles₃ G kˣ)


/-- Multiplication of `e_g ⊗ e_h` by `c (g⁻¹ h, g⁻¹ h)`. -/
def pairTwist : coendObj k (toCocycle ζ) ⊗ coendObj k (toCocycle ζ) ≅
    coendObj k (toCocycle ζ) ⊗ coendObj k (toCocycle ζ) :=
  monoIso (Equiv.refl (G × G)) (Obj.DegPreserving.refl _) fun p =>
    ζ.1.2 (p.1⁻¹ * p.2) (p.1⁻¹ * p.2)

/-- The element `∑ a_g e_g`. -/
def weighted (a : G → k) : 𝟙_ (VecG k (toCocycle ζ)) ⟶ coendObj k (toCocycle ζ) :=
  ofMat (Matrix.of fun (_ : PUnit) (g : G) => a g) (fun _ _ h => absurd rfl h)

/-- The matrix of the operator induced by the twist. -/
theorem mat_coendTwistIso (g g' : G) :
    mat (coendTwistIso ζ).hom g g' = if g = g' then (ζ.1.2 g g : k) else 0 :=
  rfl

/-- The matrix of `pairTwist`. -/
theorem mat_pairTwist (p q : G × G) :
    mat (pairTwist ζ).hom p q =
      if p = q then (ζ.1.2 (p.1⁻¹ * p.2) (p.1⁻¹ * p.2) : k) else 0 :=
  rfl

variable (h1 : ∀ a b c, (toCocycle ζ).1 a b c = 1)

include h1

/-- `pairTwist` is the twist of the two inner strands of a pair of legs. -/
theorem tensorHom_coendι_comp_pairTwist (X Y : VecG k (toCocycle ζ)) :
    (coendι X ⊗ₘ coendι Y) ≫ (pairTwist ζ).hom =
      (α_ X (ᘁX : VecG k (toCocycle ζ)) (Y ⊗ (ᘁY : VecG k (toCocycle ζ)))).hom ≫
        (X ◁ ((α_ (ᘁX : VecG k (toCocycle ζ)) Y (ᘁY : VecG k (toCocycle ζ))).inv ≫
          (((twist ζ).hom.app ((ᘁX : VecG k (toCocycle ζ)) ⊗ Y) :
              (ᘁX : VecG k (toCocycle ζ)) ⊗ Y ⟶ (ᘁX : VecG k (toCocycle ζ)) ⊗ Y) ▷
            (ᘁY : VecG k (toCocycle ζ))) ≫
          (α_ (ᘁX : VecG k (toCocycle ζ)) Y (ᘁY : VecG k (toCocycle ζ))).hom)) ≫
        (α_ X (ᘁX : VecG k (toCocycle ζ)) (Y ⊗ (ᘁY : VecG k (toCocycle ζ)))).inv ≫
          (coendι X ⊗ₘ coendι Y) := by
  let θ : X.ι × Y.ι → kˣ := fun p =>
    ζ.1.2 ((X.deg p.1)⁻¹ * Y.deg p.2) ((X.deg p.1)⁻¹ * Y.deg p.2)
  have h : ((twist ζ).hom.app ((ᘁX : VecG k (toCocycle ζ)) ⊗ Y) :
      (ᘁX : VecG k (toCocycle ζ)) ⊗ Y ⟶ (ᘁX : VecG k (toCocycle ζ)) ⊗ Y) =
      mono (Equiv.refl _) (Obj.DegPreserving.refl _) (fun p : X.ι × Y.ι => (θ p : k)) := rfl
  have hc : (α_ X (ᘁX : VecG k (toCocycle ζ)) (Y ⊗ (ᘁY : VecG k (toCocycle ζ)))).hom ≫
      (X ◁ ((α_ (ᘁX : VecG k (toCocycle ζ)) Y (ᘁY : VecG k (toCocycle ζ))).inv ≫
        (mono (Equiv.refl _) (Obj.DegPreserving.refl _) (fun p : X.ι × Y.ι => (θ p : k)) :
          (ᘁX : VecG k (toCocycle ζ)) ⊗ Y ⟶ (ᘁX : VecG k (toCocycle ζ)) ⊗ Y) ▷
            (ᘁY : VecG k (toCocycle ζ)) ≫
        (α_ (ᘁX : VecG k (toCocycle ζ)) Y (ᘁY : VecG k (toCocycle ζ))).hom)) ≫
      (α_ X (ᘁX : VecG k (toCocycle ζ)) (Y ⊗ (ᘁY : VecG k (toCocycle ζ)))).inv =
      mono (Equiv.refl _) (Obj.DegPreserving.refl _)
        (fun p : (X.ι × X.ι) × (Y.ι × Y.ι) => (θ (p.1.2, p.2.1) : k)) := by
    rw [associator_hom_eq, associator_inv_eq, associator_hom_eq, associator_inv_eq,
      mono_whiskerRight, mono_comp_mono, mono_comp_mono, whiskerLeft_mono, mono_comp_mono,
      mono_comp_mono]
    refine mono_congr (fun _ => rfl) ?_
    rintro ⟨⟨x, x'⟩, ⟨y, y'⟩⟩
    simp [h1]
    rfl
  rw [h]
  refine Eq.trans ?_ ((congrArg (· ≫ (coendι X ⊗ₘ coendι Y)) hc).symm.trans
    (by simp only [Category.assoc]; rfl))
  rw [pairTwist, monoIso_hom]
  apply hom_ext
  rintro ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ ⟨g, h⟩
  rw [mat_comp_mono, mat_mono_comp]
  change mat (coendι X) (x, x') g * mat (coendι Y) (y, y') h *
      (ζ.1.2 (g⁻¹ * h) (g⁻¹ * h) : k) =
    (θ (x', y) : k) * (mat (coendι X) (x, x') g * mat (coendι Y) (y, y') h)
  rw [mat_coendι, mat_coendι]
  by_cases h1 : x = x' ∧ X.deg x = g
  · by_cases h2 : y = y' ∧ Y.deg y = h
    · obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      simp [θ]
    · simp [h2]
  · simp [h1]

/-- The matrix of `(F ⊗ w) ∘ (Δ Λ ⊗ F)` for `Λ = ∑ a_g e_g`. -/
theorem mat_handleS (a : G → k)
    (w : coendObj k (toCocycle ζ) ⊗ coendObj k (toCocycle ζ) ⟶ 𝟙_ (VecG k (toCocycle ζ)))
    (h g : G) :
    mat ((λ_ (coendObj k (toCocycle ζ))).inv ≫
        ((weighted ζ a ≫ diagComul ζ) ▷ coendObj k (toCocycle ζ)) ≫ (α_ _ _ _).hom ≫
          (coendObj k (toCocycle ζ) ◁ w) ≫ (ρ_ (coendObj k (toCocycle ζ))).hom) h g =
      a g * mat w (g, h) PUnit.unit := by
  have hS : ∀ (u : PUnit) (q : G × G),
      mat (weighted ζ a ≫ diagComul ζ) u q = if q.1 = q.2 then a q.1 else 0 := by
    intro u q
    rw [mat_comp_apply]
    change ∑ i : G, a i * mat (diagComul ζ) i q = _
    simp only [diagComul, mat_smap]
    obtain ⟨q₁, q₂⟩ := q
    by_cases e : q₁ = q₂
    · subst e
      rw [if_pos rfl, Finset.sum_eq_single q₁ (fun b _ hb => by
        rw [if_neg fun e => hb (congrArg Prod.fst e), mul_zero]) (by simp)]
      simp
    · rw [if_neg e]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg fun e' => e ((congrArg Prod.fst e').symm.trans (congrArg Prod.snd e')), mul_zero]
  have hW : ∀ (p : (G × G) × G) (g : G),
      mat ((α_ (coendObj k (toCocycle ζ)) (coendObj k (toCocycle ζ))
          (coendObj k (toCocycle ζ))).hom ≫
        (coendObj k (toCocycle ζ) ◁ w) ≫ (ρ_ (coendObj k (toCocycle ζ))).hom) p g =
        if p.1.1 = g then mat w (p.1.2, p.2) PUnit.unit else 0 := by
    intro p g
    rw [mat_associator_hom_comp, rightUnitor_hom_eq, mat_comp_mono, mat_whiskerLeft]
    simp [h1]
    rfl
  rw [mat_leftUnitor_inv_comp, mat_comp_apply]
  change (_ : k) * ∑ q : (G × G) × G, _ = _
  rw [h1, Units.val_one, one_mul, Finset.sum_eq_single ((g, g), h)]
  · rw [mat_whiskerRight, hW, hS]
    simp
  · rintro ⟨⟨q₁, q₂⟩, q₃⟩ _ hq
    rw [mat_whiskerRight, hW, hS]
    by_cases e1 : q₁ = g
    · by_cases e3 : h = q₃
      · have e2 : q₁ ≠ q₂ := fun e => hq (by rw [← e, e1, ← e3])
        simp [e3, e2]
      · simp [e3]
    · simp [e1]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

end Lyubashenko.Graded
