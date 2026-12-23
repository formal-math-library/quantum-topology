import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyFinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FunctorHomotopy

/-!
# Extending cocones along homotopy final functors

A cocone under the restriction of a diagram along a right anodyne inclusion or along a homotopy
final functor extends to one under the diagram with the same cone point.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

/-- A colimit cylinder restricts to one along a right anodyne inclusion, and conversely. -/
theorem IsColimitCylinder.precomp_iff_rightAnodyne {A B X : SSet.{u}} [Quasicategory X]
    {k : B ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : ι₁ ≫ k = const z) (i : A ⟶ B) [Mono i]
    (hi : rightAnodyne i) :
    IsColimitCylinder (i ▷ Δ[1] ≫ k) z ↔ IsColimitCylinder k z :=
  IsColimitCylinder.precomp_iff hk i fun H H' h ↦
    (isColimitCocone_congr (η := coconeSpace_o.ofHomotopy H')
      (η' := (coconeSpace_o.reindex i _).app _ (coconeSpace_o.ofHomotopy H))
      rfl rfl (by
      change fst _ _ ▷ Δ[1] ≫ H'.h = (i ▷ _) ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ H.h
      rw [h, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        CartesianMonoidalCategory.whiskerRight_fst])).trans
      (coconeSpace_o.isColimitCocone_reindex_rightAnodyne i hi _ (coconeSpace_o.ofHomotopy H))

/-- A cylinder under the restriction of a diagram along a right anodyne inclusion extends to one
under the diagram with the same cone point. -/
theorem exists_cylinder_extension_rightAnodyne {A B X : SSet.{u}} [Quasicategory X] (i : A ⟶ B)
    [Mono i] (hi : rightAnodyne i) (F : B ⟶ X) {k' : A ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (h₀ : ι₀ ≫ k' = i ≫ F) (h₁ : ι₁ ≫ k' = const z) :
    ∃ k : B ⊗ Δ[1] ⟶ X, ι₀ ≫ k = F ∧ ι₁ ≫ k = const z ∧ i ▷ Δ[1] ≫ k = k' := by
  let H' : Homotopy (i ≫ F) (const z) := Homotopy.ofCylinder k' h₀ h₁
  have sq : CommSq
      ({ app := fun m ↦ ↾fun x ↦ x.2.elim
         naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.2.elim } :
        ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ coconeSpace_o F)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (coconeSpace_o.reindex i F)
      (yonedaEquiv.symm (coconeSpace_o.ofHomotopy H')) :=
    ⟨SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.2.elim⟩
  have := coconeSpace_o.rlp_reindex i hi F
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  let η : CoconeSimplex F (op ⦋0⦌) := yonedaEquiv sq.lift
  have hη : (coconeSpace_o.reindex i F).app _ η = coconeSpace_o.ofHomotopy H' := by
    rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  let t : B ⟶ B ⊗ Δ[0] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  let t' : A ⟶ A ⊗ Δ[0] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  refine ⟨t ▷ Δ[1] ≫ η.hom, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, η.hom_zero, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  · rw [ι₁_comp_assoc, η.hom_one, CartesianMonoidalCategory.lift_snd_assoc,
      show η.apex = z from congrArg CoconeSimplex.apex hη, yonedaEquiv_symm_zero, comp_const]
  · have h := congrArg CoconeSimplex.hom hη
    change (i ▷ _) ▷ Δ[1] ≫ η.hom = fst _ _ ▷ Δ[1] ≫ k' at h
    have ht : i ≫ t = t' ≫ i ▷ Δ[0] :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [t, t'])
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [← comp_whiskerRight_assoc, ht, comp_whiskerRight_assoc, h, ← comp_whiskerRight_assoc,
      CartesianMonoidalCategory.lift_fst, id_whiskerRight, Category.id_comp]

/-- A cylinder under the restriction along a final functor gives one under the diagram with the
same cone point, which every map sending the given one to a colimit sends to a colimit. -/
theorem exists_cylinder_extension_final {K L : Type} [SmallCategory K] [SmallCategory L]
    (Φ : K ⥤ L)
    (hΦ : ∀ l : L, Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow l Φ))))
    {X : SSet.{u}} [Quasicategory X] (F : uliftFunctor.{u, 0}.obj (nerve L) ⟶ X)
    {k' : uliftFunctor.{u, 0}.obj (nerve K) ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (h₀ : ι₀ ≫ k' = uliftFunctor.{u, 0}.map (nerveMap Φ) ≫ F) (h₁ : ι₁ ≫ k' = const z) :
    ∃ k : uliftFunctor.{u, 0}.obj (nerve L) ⊗ Δ[1] ⟶ X, ι₀ ≫ k = F ∧ ι₁ ≫ k = const z ∧
      ∀ {W : SSet.{u}} [Quasicategory W] (g : X ⟶ W),
        IsColimitCylinder (k' ≫ g) (g.app _ z) → IsColimitCylinder (k ≫ g) (g.app _ z) := by
  obtain ⟨Z, i, p, s, hi, hs, hip, hsp⟩ := exists_finalFactorisation Φ hΦ
  let U := uliftFunctor.{u, 0}
  have hi' := rightAnodyne_uliftFunctor_map.{u} hi
  have : Mono (U.map i) := rightAnodyne_le_monomorphisms _ hi'
  have hip' : U.map i ≫ U.map p = U.map (nerveMap Φ) := by rw [← U.map_comp, hip]
  have hsp' : U.map s ≫ U.map p = 𝟙 _ := by rw [← U.map_comp, hsp, U.map_id]
  obtain ⟨kZ, kZ₀, kZ₁, kZi⟩ := exists_cylinder_extension_rightAnodyne (U.map i) hi'
    (U.map p ≫ F) (k' := k') (by rw [reassoc_of% hip']; exact h₀) h₁
  refine ⟨U.map s ▷ Δ[1] ≫ kZ, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, kZ₀, reassoc_of% hsp']
  · rw [ι₁_comp_assoc, kZ₁, comp_const]
  · intro W _ g hg
    have hs' := rightAnodyne_uliftFunctor_map.{u} hs
    have : Mono (U.map s) := rightAnodyne_le_monomorphisms _ hs'
    have kZg : ι₁ ≫ kZ ≫ g = const (g.app _ z) := by
      rw [← Category.assoc, kZ₁, const_comp]
    rw [Category.assoc, IsColimitCylinder.precomp_iff_rightAnodyne kZg _ hs',
      ← IsColimitCylinder.precomp_iff_rightAnodyne kZg _ hi', reassoc_of% kZi]
    exact hg

end SSet
