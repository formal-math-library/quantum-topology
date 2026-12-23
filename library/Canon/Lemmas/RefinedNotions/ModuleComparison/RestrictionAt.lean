import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestrictColimits
import Canon.Lemmas.RefinedNotions.ModuleComparison.Restriction

/-!
# Restriction of the tuples with fixed positions

## Main results

* `RefinedNotions.IsFibreRestriction.exists_fibre`: a restriction of a family restricts to the fibres.
* `RefinedNotions.IsFibreRestriction.exists_at`: it restricts the tuples with positions `n`.
* `RefinedNotions.IsFibreRestriction.exists_iso_fibre`: its maps on the fibres.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace RefinedNotions.IsFibreRestriction

variable {X S : SSet.{u}} {p : X ⟶ S ⊗ NFin.{u}} {s₀ : S _⦋0⦌}
  {R : X ⟶ (fibre (p ≫ fst S NFin.{u}) s₀ : SSet.{u})} {ρ : X ⊗ Δ[1] ⟶ X}
  (h : IsFibreRestriction p s₀ R ρ)

include h

/-- A restriction of a family restricts to the fibres. -/
theorem exists_fibre (s : S _⦋0⦌) (n : NFin.{u} _⦋0⦌) :
    ∃ G : (fibre p (s, n) : SSet.{u}) ⟶ fibre (familyFibreProj p s₀) n,
      G ≫ (fibre (familyFibreProj p s₀) n).ι = (fibre p (s, n)).ι ≫ R :=
  ⟨_, Subcomplex.lift_ι _ (range_le_fibre _ _ _ (by
    rw [Category.assoc, h.comp_proj, ← Category.assoc]
    exact (congrArg (· ≫ snd S NFin.{u}) (fibre_ι_comp p (s, n))).trans (const_comp _ _)))⟩

/-- A restriction of a family restricts the tuples with positions `n`. -/
theorem exists_at (n : NFin.{u} _⦋0⦌) :
    ∃ (U : (fibre (p ≫ snd S NFin.{u}) n : SSet.{u}) ⟶ fibre (familyAt p n) s₀)
      (H : (fibre (p ≫ snd S NFin.{u}) n : SSet.{u}) ⊗ Δ[1] ⟶ fibre (p ≫ snd S NFin.{u}) n),
      ι₀ ≫ H = U ≫ (fibre (familyAt p n) s₀).ι ∧ ι₁ ≫ H = 𝟙 _ ∧
      (∀ y, SSet.IsCartesianEdge (familyAt p n)
        (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ H))) ∧
      H ≫ (fibre (p ≫ snd S NFin.{u}) n).ι = (fibre (p ≫ snd S NFin.{u}) n).ι ▷ Δ[1] ≫ ρ := by
  let i := (fibre (p ≫ snd S NFin.{u}) n).ι
  have hH : (i ▷ Δ[1] ≫ ρ) ≫ p ≫ snd S NFin.{u} = SSet.const n := by
    rw [Category.assoc, h.comp_snd, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]
  obtain ⟨H, hHi⟩ : ∃ H : (fibre (p ≫ snd S NFin.{u}) n : SSet.{u}) ⊗ Δ[1] ⟶
      fibre (p ≫ snd S NFin.{u}) n, H ≫ i = i ▷ Δ[1] ≫ ρ :=
    ⟨_, Subcomplex.lift_ι _ (range_le_fibre _ _ _ hH)⟩
  have hU : (ι₀ ≫ H) ≫ familyAt p n = SSet.const s₀ := by
    rw [Category.assoc, reassoc_of% hHi, ι₀_comp_assoc, reassoc_of% h.start, fibre_ι_comp,
      comp_const, comp_const]
  refine ⟨Subcomplex.lift _ (range_le_fibre _ _ _ hU), H, (Subcomplex.lift_ι _ _).symm, ?_,
    fun y => IsCartesianEdge.of_isPullback (isPullback_familyAt p n) ?_, hHi⟩
  · rw [← cancel_mono i, Category.assoc, hHi, ι₁_comp_assoc, h.target, Category.comp_id,
      Category.id_comp]
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, hHi, lift_whiskerRight_assoc, const_comp]
    exact h.isCartesianEdge _

/-- Restriction on the fibre over `(s, n)` is that of the tuples with positions `n`. -/
theorem exists_iso_fibre {s : S _⦋0⦌} {n : NFin.{u} _⦋0⦌}
    {G : (fibre p (s, n) : SSet.{u}) ⟶ fibre (familyFibreProj p s₀) n}
    (hG : G ≫ (fibre (familyFibreProj p s₀) n).ι = (fibre p (s, n)).ι ≫ R)
    {U : (fibre (p ≫ snd S NFin.{u}) n : SSet.{u}) ⟶ fibre (familyAt p n) s₀}
    {H : (fibre (p ≫ snd S NFin.{u}) n : SSet.{u}) ⊗ Δ[1] ⟶ fibre (p ≫ snd S NFin.{u}) n}
    (hU : ι₀ ≫ H = U ≫ (fibre (familyAt p n) s₀).ι)
    (hH : H ≫ (fibre (p ≫ snd S NFin.{u}) n).ι = (fibre (p ≫ snd S NFin.{u}) n).ι ▷ Δ[1] ≫ ρ) :
    ∃ a : (fibre (familyAt p n) s : SSet.{u}) ≅ fibre p (s, n),
      a.hom ≫ (fibre p (s, n)).ι =
        (fibre (familyAt p n) s).ι ≫ (fibre (p ≫ snd S NFin.{u}) n).ι ∧
      a.hom ≫ G = ((fibre (familyAt p n) s).ι ≫ U) ≫
        (fibreFibreIso (p ≫ fst S NFin.{u}) (p ≫ snd S NFin.{u}) s₀ n).hom := by
  obtain ⟨a, ha⟩ := exists_fibre_iso_of_isPullback (isPullback_familyAt p n) (s := s) (v := (s, n))
    (Prod.ext rfl (by exact InfinityCat.const_app_vertex n s))
  refine ⟨a, ha, (cancel_mono (fibre (familyFibreProj p s₀) n).ι).1
    ((cancel_mono (fibre (p ≫ fst S NFin.{u}) s₀).ι).1 ?_)⟩
  simp only [Category.assoc]
  rw [reassoc_of% hG, ← h.start, reassoc_of% ha, fibreFibreIso_hom_ι, ← reassoc_of% hU, hH,
    ι₀_comp_assoc]

end RefinedNotions.IsFibreRestriction
