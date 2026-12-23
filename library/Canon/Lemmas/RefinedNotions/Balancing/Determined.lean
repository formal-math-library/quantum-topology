import Canon.Lemmas.ComplementaryLemmas.Balancing.Unique
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Functors out of a universal balanced functor

Let `pair : C × D → T` be a universal balanced functor.  Two functors `F` and `F'` from `T` are
equivalent exactly if `F ∘ pair` and `F' ∘ pair` are, by an equivalence that respects the
balancings.  So two balancings of one functor `G : C × D → E` give equivalent functors `T → E` only
if an equivalence `G ≃ G` carries the one to the other.

## Main results

* `RefinedNotions.isMap_homotopyPrecomp`: a transformation `F → F'` respects the balancings.
* `RefinedNotions.homotopic_iff`, `RefinedNotions.homotopic_iff_of_factor`: the two statements.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open ComplementaryLemmas ComplementaryLemmas.ObjectFamily

namespace RefinedNotions

variable {V C D T E : SSet.{u}} {μ : MonoidalData V} {σ : μ.SymmetricData} {a : μ.LeftAction C}
  {b : μ.LeftAction D} {pair : C ⊗ D ⟶ T} [Quasicategory E]

/-- A transformation `F → F'` gives one `F ∘ pair → F' ∘ pair` that respects the balancings. -/
theorem isMap_homotopyPrecomp (β : Balancing σ a b pair) {F F' : T ⟶ E} (H : SSet.Homotopy F F') :
    (β.comp F).IsMap (β.comp F') (SSet.KanHomotopy.homotopyPrecomp pair H) := by
  rw [Balancing.isMap_iff]
  intro K v c d
  have a₀ : ι₀ ≫ (lift v.toMap (lift c.toMap d.toMap) ▷ Δ[1]) ≫ β.hom.h =
      lift (obj₂ a.act v c).toMap d.toMap ≫ pair := by
    rw [ι₀_comp_assoc, β.hom.h₀]; simp
  have a₁ : ι₁ ≫ (lift v.toMap (lift c.toMap d.toMap) ▷ Δ[1]) ≫ β.hom.h =
      lift c.toMap (obj₂ b.act v d).toMap ≫ pair := by
    rw [ι₁_comp_assoc, β.hom.h₁]; simp [comp_lift_assoc]
  have h := homMk_naturality H.h a₀ a₁ (by rw [H.h₀]) (by rw [H.h₁])
    (f₀ := obj₂ (pair ≫ F) (obj₂ a.act v c) d) (f₁ := obj₂ (pair ≫ F') (obj₂ a.act v c) d)
    (g₀ := obj₂ (pair ≫ F) c (obj₂ b.act v d)) (g₁ := obj₂ (pair ≫ F') c (obj₂ b.act v d))
    (by rw [ι₀_comp_assoc, H.h₀]; simp) (by rw [ι₁_comp_assoc, H.h₁]; simp)
    (by rw [ι₀_comp_assoc, H.h₀]; simp) (by rw [ι₁_comp_assoc, H.h₁]; simp)
    (by rw [← Category.assoc, a₀]; simp) (by rw [← Category.assoc, a₁]; simp)
    (by rw [← Category.assoc, a₀]; simp) (by rw [← Category.assoc, a₁]; simp)
  simp only [comp_whiskerRight, Category.assoc] at h
  exact h

/-- The inverse of an equivalence that respects the balancings respects them. -/
theorem exists_inverse_isMap {G G' : C ⊗ D ⟶ E} {γ : Balancing σ a b G} {γ' : Balancing σ a b G'}
    {θ : SSet.Homotopy G G'} (hθ : θ.ComponentwiseInvertible) (hm : γ.IsMap γ' θ) :
    ∃ η : SSet.Homotopy G' G, η.ComponentwiseInvertible ∧ γ'.IsMap γ η := by
  let m : (⟨G⟩ : ObjectFamily (C ⊗ D) E) ⟶ ⟨G'⟩ := homMk θ.h θ.h₀ θ.h₁
  have : IsIso m :=
    isIso_homMk θ.h₀ θ.h₁ ((CoherentMonoidal.componentwiseInvertible_iff _).1 hθ)
  refine ⟨homotopy (inv m) rfl rfl, componentwiseInvertible_homotopy _ _ _, ?_⟩
  rw [Balancing.isMap_iff] at hm ⊢
  intro K v c d
  have key (c : ObjectFamily K C) (d : ObjectFamily K D) :
      app₂ θ c d ≫ app₂ (homotopy (inv m) rfl rfl : SSet.Homotopy G' G) c d = 𝟙 _ := by
    have e := restrict_comp (lift c.toMap d.toMap) m (inv m) (f' := obj₂ G c d)
      (g' := obj₂ G' c d) (k' := obj₂ G c d) rfl rfl rfl
    rw [IsIso.hom_inv_id, restrict_id, restrict_homMk] at e
    exact e.symm
  have key' (c : ObjectFamily K C) (d : ObjectFamily K D) :
      app₂ (homotopy (inv m) rfl rfl : SSet.Homotopy G' G) c d ≫ app₂ θ c d = 𝟙 _ := by
    have e := restrict_comp (lift c.toMap d.toMap) (inv m) m (f' := obj₂ G' c d)
      (g' := obj₂ G c d) (k' := obj₂ G' c d) rfl rfl rfl
    rw [IsIso.inv_hom_id, restrict_id, restrict_homMk] at e
    exact e.symm
  have h := hm v c d
  calc _ = app₂ (homotopy (inv m) rfl rfl : SSet.Homotopy G' G) (obj₂ a.act v c) d ≫
        (app₂ θ (obj₂ a.act v c) d ≫ balance γ'.hom v c d) ≫
          app₂ (homotopy (inv m) rfl rfl : SSet.Homotopy G' G) c (obj₂ b.act v d) := by
        rw [Category.assoc, ← Category.assoc _ (app₂ θ _ _), key', Category.id_comp]
    _ = _ := by rw [← h, Category.assoc, key, Category.comp_id]

variable {P : SSet.{u} → Prop} {L : MorphismProperty SSet.{u}} {β : Balancing σ a b pair}

/-- **Functors out of a universal balanced functor** are equivalent exactly if their composites with
it are, by an equivalence that respects the balancings. -/
theorem homotopic_iff (h : β.IsUniversal P L) (hE : P E) {F F' : T ⟶ E} (hF : L F) (hF' : L F') :
    (∃ H : SSet.Homotopy F F', H.ComponentwiseInvertible) ↔
      ∃ θ : SSet.Homotopy (pair ≫ F) (pair ≫ F'), θ.ComponentwiseInvertible ∧
        (β.comp F).IsMap (β.comp F') θ :=
  ⟨fun ⟨H, hH⟩ => ⟨_, (CoherentMonoidal.componentwiseInvertible_iff _).2 fun x => by
      rw [show (KanHomotopy.homotopyPrecomp pair H).h = (pair ▷ Δ[1]) ≫ H.h from rfl,
        lift_whiskerRight_assoc, SSet.const_comp]
      exact (CoherentMonoidal.componentwiseInvertible_iff _).1 hH _,
    isMap_homotopyPrecomp β H⟩, fun ⟨θ, hθ, hm⟩ => h.unique hE hF hF' θ hθ hm⟩

/-- **The balancing matters**: two balancings `γ` and `γ'` of one functor `G` give equivalent
functors `F` and `F'` out of `T` exactly if an equivalence `G ≃ G` carries `γ` to `γ'`. -/
theorem homotopic_iff_of_factor (h : β.IsUniversal P L) (hE : P E) {F F' : T ⟶ E} (hF : L F)
    (hF' : L F') {G : C ⊗ D ⟶ E} {γ γ' : Balancing σ a b G} {θ : SSet.Homotopy (pair ≫ F) G}
    {θ' : SSet.Homotopy (pair ≫ F') G} (hθ : θ.ComponentwiseInvertible)
    (hθ' : θ'.ComponentwiseInvertible) (hm : (β.comp F).IsMap γ θ)
    (hm' : (β.comp F').IsMap γ' θ') :
    (∃ H : SSet.Homotopy F F', H.ComponentwiseInvertible) ↔
      ∃ η : SSet.Homotopy G G, η.ComponentwiseInvertible ∧ γ.IsMap γ' η := by
  rw [homotopic_iff h hE hF hF']
  constructor
  · rintro ⟨ζ, hζ, hn⟩
    obtain ⟨i, hi, hi'⟩ := exists_inverse_isMap hθ hm
    exact ⟨_, componentwiseInvertible_compHomotopy
      (componentwiseInvertible_compHomotopy hi hζ) hθ',
      Balancing.IsMap.trans (Balancing.IsMap.trans hi' hn) hm'⟩
  · rintro ⟨η, hη, hn⟩
    obtain ⟨i, hi, hi'⟩ := exists_inverse_isMap hθ' hm'
    exact ⟨_, componentwiseInvertible_compHomotopy
      (componentwiseInvertible_compHomotopy hθ hη) hi,
      Balancing.IsMap.trans (Balancing.IsMap.trans hm hn) hi'⟩

end RefinedNotions
