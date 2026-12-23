import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Couniversal arrows out of products

Let `Φ (N ⊗ c)` be identified with values `R (N, T c)`, naturally in `N` and `c`.  Then an arrow
`T c ⟶ A` gives arrows `Φ (N ⊗ c) ⟶ R (N, A)`.  If these are couniversal for one identification,
then they are so for every other, as soon as an endomorphism of the functor `N ↦ N ⊗ c` is
invertible when it agrees with automorphisms on the maps into `c` from some invertible objects.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.productArrow`: the arrows.
* `SatakeTheory.CoarseFunctor.bijective_productArrow`: the statement.
-/

open CategoryTheory Category Functor MonoidalCategory

namespace SatakeTheory.CoarseFunctor

variable {C P K D : Type*} [Category* C] [Category* P] [Category* K] [Category* D]
  [MonoidalCategory C] {p : P ⥤ C} {Φ : C ⥤ D} {T : P ⥤ K} {R : C × K ⥤ D}

/-- The arrow out of a product that an identification of products with values gives. -/
def productArrow (κ : (𝟭 C).prod p ⋙ tensor C ⋙ Φ ≅ (𝟭 C).prod T ⋙ R) {c : P} {A : K}
    (e : T.obj c ⟶ A) (N : C) : Φ.obj (N ⊗ p.obj c) ⟶ R.obj (N, A) :=
  κ.hom.app (N, c) ≫ R.map (Prod.mkHom (𝟙 N) e)

variable (κ κ' : (𝟭 C).prod p ⋙ tensor C ⋙ Φ ≅ (𝟭 C).prod T ⋙ R) {c c' : P} {A : K}
  (e : T.obj c ⟶ A)

/-- The arrows are natural in both factors. -/
theorem map_comp_productArrow {N N' : C} (f : N ⟶ N') (t : c' ⟶ c) :
    Φ.map (f ⊗ₘ p.map t) ≫ productArrow κ e N' =
      κ.hom.app (N, c') ≫ R.map (Prod.mkHom f (T.map t ≫ e)) := by
  have h := κ.hom.naturality (Prod.mkHom f t : (N, c') ⟶ (N', c))
  dsimp at h
  rw [productArrow, reassoc_of% h, ← R.map_comp]
  congr 2
  ext <;> simp

/-- The arrows are natural in the first factor. -/
theorem map_whiskerRight_comp_productArrow {N N' : C} (f : N ⟶ N') :
    Φ.map (f ▷ p.obj c) ≫ productArrow κ e N' =
      productArrow κ e N ≫ R.map (Prod.mkHom f (𝟙 A)) := by
  have h := map_comp_productArrow κ e f (𝟙 c)
  rw [p.map_id, tensorHom_id] at h
  rw [h, productArrow, assoc, ← R.map_comp]
  congr 2
  ext <;> simp

/-- The arrows are natural in the second factor. -/
theorem map_whiskerLeft_comp_productArrow (N : C) (t : c' ⟶ c) :
    Φ.map (N ◁ p.map t) ≫ productArrow κ e N = productArrow κ (T.map t ≫ e) N := by
  have h := map_comp_productArrow κ e (𝟙 N) t
  rwa [id_tensorHom] at h

variable {κ e}

/-- **Couniversal arrows out of products do not depend on the identification.** -/
theorem bijective_productArrow
    (hκ : ∀ N G, Function.Bijective fun g : G ⟶ N ⊗ p.obj c => Φ.map g ≫ productArrow κ e N)
    {𝒮 : P → Prop} (h𝒮 : ∀ S, 𝒮 S → (tensorRight (p.obj S)).IsEquivalence)
    (h : ∀ z : tensorRight (p.obj c) ⟶ tensorRight (p.obj c), (∀ S, 𝒮 S →
      ∃ a : tensorRight (p.obj c) ≅ tensorRight (p.obj c), ∀ (t : S ⟶ c) N,
        N ◁ p.map t ≫ z.app N = N ◁ p.map t ≫ a.hom.app N) → IsIso z) (N G : C) :
    Function.Bijective fun g : G ⟶ N ⊗ p.obj c => Φ.map g ≫ productArrow κ' e N := by
  -- natural endomorphisms from natural transformations to the values
  have key (θ : ∀ N, Φ.obj (N ⊗ p.obj c) ⟶ R.obj (N, A)) (hθ : ∀ {N N'} (f : N ⟶ N'),
      Φ.map (f ▷ p.obj c) ≫ θ N' = θ N ≫ R.map (Prod.mkHom f (𝟙 A))) :
      ∃ z : tensorRight (p.obj c) ⟶ tensorRight (p.obj c), ∀ N,
        Φ.map (z.app N) ≫ productArrow κ e N = θ N := by
    choose z hz using fun N => (hκ N _).2 (θ N)
    refine ⟨{ app := z, naturality := fun N N' f => (hκ N' _).1 ?_ }, hz⟩
    dsimp at hz ⊢
    rw [Φ.map_comp, assoc, hz, hθ, Φ.map_comp, assoc, map_whiskerRight_comp_productArrow,
      reassoc_of% hz]
  obtain ⟨z, hz⟩ := key (productArrow κ' e) fun f => map_whiskerRight_comp_productArrow κ' e f
  have : IsIso z := h z fun S hS => by
    have := h𝒮 S hS
    -- the two identifications differ by a natural automorphism
    let α : tensorRight (p.obj S) ⋙ Φ ≅ tensorRight (p.obj S) ⋙ Φ :=
      NatIso.ofComponents (fun N => κ'.app (N, S) ≪≫ (κ.app (N, S)).symm) fun {N N'} f => by
        have h₁ := κ'.hom.naturality (Prod.mkHom f (𝟙 S))
        have h₂ := κ.inv.naturality (Prod.mkHom f (𝟙 S))
        dsimp at h₁ h₂ ⊢
        simp only [CategoryTheory.Functor.map_id, tensorHom_id] at h₁ h₂
        rw [reassoc_of% h₁, h₂, assoc]
    let β : Φ ≅ Φ := (FullyFaithful.ofFullyFaithful
      ((whiskeringLeft C C D).obj (tensorRight (p.obj S)))).preimageIso α
    have hβ (N : C) : β.hom.app (N ⊗ p.obj S) = κ'.hom.app (N, S) ≫ κ.inv.app (N, S) :=
      congrArg (fun γ : tensorRight (p.obj S) ⋙ Φ ⟶ _ => γ.app N) (FullyFaithful.map_preimage
        (FullyFaithful.ofFullyFaithful ((whiskeringLeft C C D).obj (tensorRight (p.obj S)))) α.hom)
    have nat (b : Φ ⟶ Φ) {N N'} (f : N ⟶ N') :
        Φ.map (f ▷ p.obj c) ≫ b.app _ ≫ productArrow κ e N' =
          (b.app _ ≫ productArrow κ e N) ≫ R.map (Prod.mkHom f (𝟙 A)) := by
      rw [b.naturality_assoc, map_whiskerRight_comp_productArrow, assoc]
    obtain ⟨a, ha⟩ := key (fun N => β.hom.app _ ≫ productArrow κ e N) (nat β.hom)
    obtain ⟨a', ha'⟩ := key (fun N => β.inv.app _ ≫ productArrow κ e N) (nat β.inv)
    refine ⟨⟨a, a', ?_, ?_⟩, fun t N => (hκ N _).1 ?_⟩
    · ext N
      refine (hκ N _).1 ?_
      dsimp at ha ha' ⊢
      rw [Φ.map_comp, assoc, ha', β.inv.naturality_assoc, ha, Φ.map_id, Iso.inv_hom_id_app_assoc,
        id_comp]
    · ext N
      refine (hκ N _).1 ?_
      dsimp at ha ha' ⊢
      rw [Φ.map_comp, assoc, ha, β.hom.naturality_assoc, ha', Φ.map_id, Iso.hom_inv_id_app_assoc,
        id_comp]
    · dsimp at hz ha ⊢
      rw [Φ.map_comp, assoc, hz, map_whiskerLeft_comp_productArrow, Φ.map_comp, assoc, ha,
        β.hom.naturality_assoc, map_whiskerLeft_comp_productArrow, hβ, productArrow, productArrow,
        assoc, Iso.inv_hom_id_app_assoc]
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp
    ((hκ N G).comp (((asIso z).app N).homToEquiv.bijective))
  dsimp at hz ⊢
  rw [Φ.map_comp, assoc, hz]

end SatakeTheory.CoarseFunctor
