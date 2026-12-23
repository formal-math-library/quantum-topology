import Canon.Lemmas.InfinityCat.CartesianAdjunction
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestrictColimits

/-!
# Restriction of the tuples with fixed positions is a right adjoint

## Main results

* `RefinedNotions.nonempty_adjunction_familyAt`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace RefinedNotions

/-- **Restriction is right adjoint to transport** on the tuples with positions `n`. -/
theorem nonempty_adjunction_familyAt {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S ⊗ NFin.{u}}
    (hp : InnerFibration p) {s₀ s : S _⦋0⦌} {f : Edge s₀ s}
    (hf : ∀ {K : SSet.{u}} (w : K ⊗ Δ[1] ⟶ S), ι₀ ≫ w = SSet.const s₀ → ι₁ ≫ w = SSet.const s →
      w = snd K Δ[1] ≫ SSet.yonedaEquiv.symm f.edge) {n : NFin.{u} _⦋0⦌}
    {U : (fibre (p ≫ snd S NFin.{u}) n : SSet.{u}) ⟶ fibre (familyAt p n) s₀}
    {H : (fibre (p ≫ snd S NFin.{u}) n : SSet.{u}) ⊗ Δ[1] ⟶ fibre (p ≫ snd S NFin.{u}) n}
    (h₀ : ι₀ ≫ H = U ≫ (fibre (familyAt p n) s₀).ι) (h₁ : ι₁ ≫ H = 𝟙 _)
    (hH : ∀ y, SSet.IsCartesianEdge (familyAt p n)
      (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ H)))
    (hs₀ : Quasicategory (fibre (familyAt p n) s₀ : SSet.{u}))
    (hs : Quasicategory (fibre (familyAt p n) s : SSet.{u}))
    {F : (⟨_, hs₀⟩ : SSet.QCat.{u}) ⟶ ⟨_, hs⟩} (hF : IsAssociatedFunctor (familyAt p n) f F.hom) :
    Nonempty (InfinityCat.Adjunction F
      (ObjectProperty.homMk ((fibre (familyAt p n) s).ι ≫ U) : (⟨_, hs⟩ : SSet.QCat.{u}) ⟶ _)) := by
  let q := familyAt p n
  have : InnerFibration q := ⟨MorphismProperty.of_isPullback (isPullback_familyAt p n) hp.mem⟩
  obtain ⟨T, hT, hT₀, hT₁⟩ := hF
  have h0 : (SSet.yonedaEquiv.symm f.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = s₀ :=
    (yonedaEquiv_symm_app_zero _).trans f.src_eq
  have h1 : (SSet.yonedaEquiv.symm f.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = s :=
    (yonedaEquiv_symm_app_one _).trans f.tgt_eq
  have hl : ∀ (r : S _⦋0⦌) {K : SSet.{u}} (g : K ⟶ (fibre (p ≫ snd S NFin.{u}) n : SSet.{u})),
      g ≫ q = SSet.const r → ∃ g', g' ≫ (fibre q r).ι = g :=
    fun r K g hg => ⟨_, Subcomplex.lift_ι _ (range_le_fibre _ _ _ hg)⟩
  refine nonempty_adjunction_of_isCartesianEdge (p := q) (C := ⟨_, hs₀⟩) (D := ⟨_, hs⟩)
    (SSet.yonedaEquiv.symm f.edge) (fibre q s₀).ι (fun g hg => hl s₀ g (hg.trans (by rw [h0])))
    (fibre q s).ι ((fibre_ι_comp q s).trans (by rw [h1]))
    (fun g hg => hl s g (hg.trans (by rw [h1]))) F T
    ((Equiv.apply_symm_apply SSet.yonedaEquiv f.edge).symm ▸ hT) hT₀ hT₁ _
    ((fibre q s).ι ▷ Δ[1] ≫ H) ?_ ?_ ?_ fun d => ?_
  · refine hf _ ?_ ?_
    · rw [Category.assoc, ι₀_comp_assoc, reassoc_of% h₀, fibre_ι_comp, comp_const, comp_const]
    · rw [Category.assoc, ι₁_comp_assoc, reassoc_of% h₁, fibre_ι_comp]
  · rw [ι₀_comp_assoc, h₀]
    exact (Category.assoc _ _ _).symm
  · rw [ι₁_comp_assoc, h₁, Category.comp_id]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hH _

end RefinedNotions
