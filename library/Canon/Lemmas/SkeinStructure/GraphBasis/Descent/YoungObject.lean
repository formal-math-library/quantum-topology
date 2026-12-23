/-
The Young objects of `H^{N,K}` under a change of the field.
-/
import Canon.Lemmas.Homfly.SUNSkein.YoungImage
import Canon.Lemmas.SkeinStructure.GraphBasis.Descent.SUNExtension

/-!
# The Young objects over the larger field

## Main results

* `SkeinStructure.GraphBasis.nonempty_sunExtension_young_iso`: the object of a diagram goes to
  the object of that diagram.
-/

open CategoryTheory MonoidalCategory Homfly Functor.LaxMonoidal Functor.OplaxMonoidal Idempotents

universe w w'

noncomputable section

namespace SkeinStructure.GraphBasis

/-- Isomorphic idempotents give isomorphic objects of the envelope. -/
theorem nonempty_iso_of_intertwining {C : Type*} [Category C] {P Q : Karoubi C} (E : P.X ≅ Q.X)
    (h : P.p ≫ E.hom = E.hom ≫ Q.p) : Nonempty (P ≅ Q) := by
  have h' : E.inv ≫ P.p = Q.p ≫ E.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨{ hom := ⟨P.p ≫ E.hom, ?_⟩, inv := ⟨Q.p ≫ E.inv, ?_⟩,
            hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · rw [Category.assoc, ← h, P.idem_assoc, P.idem_assoc]
  · rw [Category.assoc, h', Q.idem_assoc, Q.idem_assoc]
  · apply Karoubi.Hom.ext
    change (P.p ≫ E.hom) ≫ Q.p ≫ E.inv = P.p
    rw [Category.assoc, ← reassoc_of% h, P.idem_assoc, Iso.hom_inv_id, Category.comp_id]
  · apply Karoubi.Hom.ext
    change (Q.p ≫ E.inv) ≫ P.p ≫ E.hom = Q.p
    rw [Category.assoc, reassoc_of% h', Q.idem_assoc, Iso.inv_hom_id, Category.comp_id]

variable {K₁ : Type w} [Field K₁] {K₂ : Type w'} [Field K₂] (φ : K₁ →+* K₂) {N : ℕ}
  (x s : K₁ˣ)

/-- **The object of a diagram goes to the object of that diagram.** -/
theorem nonempty_sunExtension_young_iso {μ : YoungDiagram} {l : ℕ} (hl : orderOf (s ^ 2) = l)
    (h₁ : μ.colLen 0 < N) (h₂ : μ.rowLen 0 ≤ l - N) :
    Nonempty ((sunExtension (N := N) φ x s).obj (SUNSkeinCategory.young x s μ).obj ≅
      (SUNSkeinCategory.young (Units.map (φ : K₁ →* K₂) x)
        (Units.map (φ : K₁ →* K₂) s) μ).obj) := by
  have hs : Function.Injective (Units.map (φ : K₁ →* K₂)) := Units.map_injective φ.injective
  have hl' : orderOf (Units.map (φ : K₁ →* K₂) s ^ 2) = l := by
    rw [← map_pow, orderOf_injective _ hs, hl]
  have hy := CouponSkeinCategory.youngMorphism_comp_self (k := K₁) (N := N) x s hl h₁ h₂
  have hy' := CouponSkeinCategory.youngMorphism_comp_self (k := K₂) (N := N)
    (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s) hl' h₁ h₂
  rw [SUNSkeinCategory.young_obj x s (mem_completionLabels_of_reduced hl h₁ h₂) hy,
    SUNSkeinCategory.young_obj _ _ (mem_completionLabels_of_reduced hl' h₁ h₂) hy']
  let _ := restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  have := monoidalLinear_restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  have : (couponExtension (N := N) φ x s).Linear K₁ :=
    { map_smul := fun f r => couponExtension_map_smul φ x s r f }
  let e : (couponExtension (N := N) φ x s).obj (CouponSkeinCategory.obj x s [false]) ≅
      CouponSkeinCategory.obj (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s) [false] :=
    Iso.refl _
  have h := map_youngMorphism (couponExtension (N := N) φ x s) e x s μ
  rw [youngMorphism_map φ (C := ExtendedCouponSkein (N := N) φ x s) (fun _ _ _ _ => rfl)] at h
  obtain ⟨i⟩ := nonempty_iso_of_intertwining
    (P := ((completedExtension φ x s).obj (TensorCat.idempotentCompletion.mk _ _ hy) :
      Karoubi (ExtendedCouponSkein (N := N) φ x s)))
    (Q := (TensorCat.idempotentCompletion.mk _ _ hy' :
      Karoubi (ExtendedCouponSkein (N := N) φ x s)))
    (powImageIso (couponExtension (N := N) φ x s) e μ.cells.card) h
  exact ⟨(extendedIdeal φ x s).quotientFunctor.mapIso i⟩

end SkeinStructure.GraphBasis

end
