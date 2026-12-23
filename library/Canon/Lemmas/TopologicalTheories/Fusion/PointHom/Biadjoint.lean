/-
2-morphisms between images under a left biadjoint, through a point.
-/
import Canon.CategoryTheory.Bicategory.Basic
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Points of a left biadjoint

Let `η : 1 ⟶ G F` and `ε : F G ⟶ 1` be the unit and the counit of a biadjunction and let every
component `η_y` have a right adjoint `v`.  Then a 2-morphism between images of `F` is the same as
a 2-morphism of the source into `(f ≫ η_y) ≫ v`, followed by a point.

* `FarTopology.Fusion.isEquivalence_precompUnit`: the hom functor of a biadjunction.
* `FarTopology.Fusion.exists_points`: the points.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace FarTopology.Fusion

variable {A : Type u} [Bicategory.{w, v} A] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {F : A ⥤ᵖ B} {G : B ⥤ᵖ A}
  (η : Pseudofunctor.StrongTrans (Pseudofunctor.id A) (F.comp G))
  (ε : Pseudofunctor.StrongTrans (G.comp F) (Pseudofunctor.id B))

/-- Mapping along a right biadjoint and composing with the unit is an equivalence of categories
of 1-morphisms. -/
theorem isEquivalence_precompUnit
    (zig : ∀ a, IsEquivalence (F.map (η.app a) ≫ ε.app (F.obj a)))
    (zag : ∀ b, IsEquivalence (η.app (G.obj b) ≫ G.map (ε.app b))) (a : A) (b : B) :
    (G.mapFunctor (F.obj a) b ⋙
      (precomp (G.obj b) (η.app a : a ⟶ G.obj (F.obj a)))).IsEquivalence := by
  let u (a : A) : a ⟶ G.obj (F.obj a) := η.app a
  let c (b : B) : F.obj (G.obj b) ⟶ b := ε.app b
  let n (g : a ⟶ G.obj b) : g ≫ u (G.obj b) ≅ u a ≫ G.map (F.map g) := η.naturality g
  have hn {g g' : a ⟶ G.obj b} (θ : g ⟶ g') :
      θ ▷ u (G.obj b) ≫ (n g').hom = (n g).hom ≫ u a ◁ G.map₂ (F.map₂ θ) :=
    η.naturality_naturality θ
  let m (h : F.obj a ⟶ b) : F.map (G.map h) ≫ c b ≅ c (F.obj a) ≫ h := ε.naturality h
  have hm {h h' : F.obj a ⟶ b} (θ : h ⟶ h') :
      F.map₂ (G.map₂ θ) ▷ c b ≫ (m h').hom = (m h).hom ≫ c (F.obj a) ◁ θ :=
    ε.naturality_naturality θ
  let Φ := G.mapFunctor (F.obj a) b ⋙ precomp (G.obj b) (u a)
  let Ψ := F.mapFunctor a (G.obj b) ⋙ postcomp (F.obj a) (c b)
  let e₁ : Φ ⋙ Ψ ≅ precomp b (F.map (u a) ≫ c (F.obj a)) :=
    NatIso.ofComponents (fun h => whiskerRightIso (F.mapComp (u a) (G.map h)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (m h) ≪≫ (α_ _ _ _).symm)
      fun {h h'} θ => by
        change F.map₂ (u a ◁ G.map₂ θ) ▷ c b ≫
            ((F.mapComp (u a) (G.map h')).hom ▷ c b ≫ (α_ _ _ _).hom ≫ _ ◁ (m h').hom ≫
              (α_ _ _ _).inv) =
          ((F.mapComp (u a) (G.map h)).hom ▷ c b ≫ (α_ _ _ _).hom ≫ _ ◁ (m h).hom ≫
              (α_ _ _ _).inv) ≫ (F.map (u a) ≫ c (F.obj a)) ◁ θ
        simp [F.map₂_whisker_left]
        rw [← Bicategory.whiskerLeft_comp_assoc, hm]
        simp
  let e₂ : Ψ ⋙ Φ ≅ postcomp a (u (G.obj b) ≫ G.map (c b)) :=
    NatIso.ofComponents (fun g => whiskerLeftIso _ (G.mapComp (F.map g) (c b)) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (n g).symm _ ≪≫ α_ _ _ _)
      fun {g g'} θ => by
        have h := congrArg (fun x => (n g).inv ≫ x ≫ (n g').inv) (hn θ)
        simp at h
        change u a ◁ G.map₂ (F.map₂ θ ▷ c b) ≫
            (u a ◁ (G.mapComp (F.map g') (c b)).hom ≫ (α_ _ _ _).inv ≫ (n g').inv ▷ G.map (c b) ≫
              (α_ _ _ _).hom) =
          (u a ◁ (G.mapComp (F.map g) (c b)).hom ≫ (α_ _ _ _).inv ≫ (n g).inv ▷ G.map (c b) ≫
              (α_ _ _ _).hom) ≫ θ ▷ (u (G.obj b) ≫ G.map (c b))
        simp [G.map₂_whisker_right]
        have h' := congrArg (· ▷ G.map (c b)) h
        simp only [comp_whiskerRight, whisker_assoc, Category.assoc] at h'
        rw [reassoc_of% h']
        simp
  obtain ⟨_, ⟨i⟩, ⟨j⟩⟩ := zig a
  obtain ⟨_, ⟨i'⟩, ⟨j'⟩⟩ := zag b
  have : (Φ ⋙ Ψ).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ e₁.symm
      (precompEquivalenceOfIso i j b).isEquivalence_functor
  have : (Ψ ⋙ Φ).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ e₂.symm
      (postcompEquivalenceOfIso i' j' a).isEquivalence_functor
  exact Functor.isEquivalence_of_comp_comp Φ Ψ Φ

omit ε in
/-- A 2-morphism between images whiskered on the left, seen through the unit. -/
theorem unit_conj_whiskerLeft {x y y' : A} (f : x ⟶ y) {g g' : y ⟶ y'}
    (ψ : F.map g ⟶ F.map g') :
    let u (a : A) : a ⟶ G.obj (F.obj a) := η.app a
    let n {a a' : A} (h : a ⟶ a') : h ≫ u a' ≅ u a ≫ G.map (F.map h) := η.naturality h
    (n (f ≫ g)).hom ≫ u x ◁ G.map₂ ((F.mapComp f g).hom ≫ F.map f ◁ ψ ≫
        (F.mapComp f g').inv) =
      ((α_ f g (u y')).hom ≫ f ◁ ((n g).hom ≫ u y ◁ G.map₂ ψ ≫ (n g').inv) ≫
        (α_ f g' (u y')).inv) ≫ (n (f ≫ g')).hom := by
  intro u n
  have hc (g : y ⟶ y') : (n (f ≫ g)).hom = ((α_ f g (u y')).hom ≫ f ◁ (n g).hom ≫
      (α_ _ _ _).inv ≫ (n f).hom ▷ G.map (F.map g) ≫ (α_ _ _ _).hom) ≫
      u x ◁ ((G.mapComp (F.map f) (F.map g)).inv ≫ G.map₂ (F.mapComp f g).inv) := by
    have h : (n (f ≫ g)).hom ≫ u x ◁ (G.map₂ (F.mapComp f g).hom ≫
        (G.mapComp (F.map f) (F.map g)).hom) =
          𝟙 _ ▷ u y' ≫ (α_ f g (u y')).hom ≫ f ◁ (n g).hom ≫
            (α_ _ _ _).inv ≫ (n f).hom ▷ G.map (F.map g) ≫ (α_ _ _ _).hom :=
      η.naturality_comp f g
    rw [id_whiskerRight, Category.id_comp] at h
    rw [← h]
    simp [← Bicategory.whiskerLeft_comp]
  rw [hc g, hc g']
  simp only [G.map₂_comp, G.map₂_whisker_left, Category.assoc, Bicategory.whiskerLeft_comp]
  have c₁ {W : x ⟶ G.obj (F.obj y')} (h : u x ≫ G.map (F.map f ≫ F.map g) ⟶ W) :
      u x ◁ G.map₂ (F.mapComp f g).inv ≫ u x ◁ G.map₂ (F.mapComp f g).hom ≫ h = h := by
    rw [← Bicategory.whiskerLeft_comp_assoc, ← G.map₂_comp, Iso.inv_hom_id, G.map₂_id,
      Bicategory.whiskerLeft_id, Category.id_comp]
  have c₂ : (α_ f (u y) (G.map (F.map g))).inv ≫ (n f).hom ▷ G.map (F.map g) ≫
      (α_ _ _ _).hom ≫ u x ◁ G.map (F.map f) ◁ G.map₂ ψ = f ◁ u y ◁ G.map₂ ψ ≫
        (α_ f (u y) (G.map (F.map g'))).inv ≫ (n f).hom ▷ G.map (F.map g') ≫ (α_ _ _ _).hom := by
    rw [← associator_naturality_right, ← whisker_exchange_assoc,
      ← associator_inv_naturality_right_assoc]
  rw [c₁, whiskerLeft_inv_hom_assoc, reassoc_of% c₂]
  simp

omit η ε in
/-- Transposition along an adjunction commutes with whiskering on the left. -/
theorem homEquiv₂_whiskerLeft {x y a b : A} {l : a ⟶ b} {r : b ⟶ a}
    (adj : Bicategory.Adjunction l r) (f : x ⟶ y) {g : y ⟶ a} {h : y ⟶ b} (X : g ≫ l ⟶ h) :
    adj.homEquiv₂ ((α_ f g l).hom ≫ f ◁ X) = f ◁ adj.homEquiv₂ X ≫ (α_ f h r).inv := by
  simp only [Bicategory.Adjunction.homEquiv₂_apply]
  bicategory

omit η ε in
/-- Points from cells `n` natural in the 1-morphism and compatible with whiskering on the left. -/
theorem exists_points_of_natural (u : ∀ a : A, a ⟶ G.obj (F.obj a))
    (n : ∀ {a a' : A} (h : a ⟶ a'), h ≫ u a' ≅ u a ≫ G.map (F.map h))
    (hn : ∀ {a a' : A} {f g : a ⟶ a'} (χ : f ⟶ g),
      χ ▷ u a' ≫ (n g).hom = (n f).hom ≫ u a ◁ G.map₂ (F.map₂ χ))
    (hw : ∀ {x y y' : A} (f : x ⟶ y) {g g' : y ⟶ y'} (ψ : F.map g ⟶ F.map g'),
      (n (f ≫ g)).hom ≫ u x ◁ G.map₂ ((F.mapComp f g).hom ≫ F.map f ◁ ψ ≫
          (F.mapComp f g').inv) =
        ((α_ f g (u y')).hom ≫ f ◁ ((n g).hom ≫ u y ◁ G.map₂ ψ ≫ (n g').inv) ≫
          (α_ f g' (u y')).inv) ≫ (n (f ≫ g')).hom)
    {y : A} (hΦ : ∀ x : A,
      (G.mapFunctor (F.obj x) (F.obj y) ⋙ precomp (G.obj (F.obj y)) (u x)).IsEquivalence)
    {r : G.obj (F.obj y) ⟶ y} (adj : Bicategory.Adjunction (u y) r) :
    ∃ (ι : 𝟙 y ⟶ u y ≫ r) (ρ : F.map (u y ≫ r) ⟶ F.map (𝟙 y)), F.map₂ ι ≫ ρ = 𝟙 _ ∧
      ∀ {x : A} (f f' : x ⟶ y), Function.Bijective fun φ : f ⟶ f' ≫ u y ≫ r =>
        F.map₂ φ ≫ ((F.mapComp f' (u y ≫ r)).hom ≫ F.map f' ◁ ρ ≫
          (F.mapComp f' (𝟙 y)).inv) ≫ F.map₂ (ρ_ f').hom := by
  let Θ {x : A} (f f' : x ⟶ y) : (F.map f ⟶ F.map f') ≃ (f ⟶ (f' ≫ u y) ≫ r) :=
    have := hΦ x
    ((Functor.FullyFaithful.ofFullyFaithful
        (G.mapFunctor (F.obj x) (F.obj y) ⋙ precomp (G.obj (F.obj y)) (u x))).homEquiv.trans
      (Iso.homCongr (n f).symm (n f').symm)).trans adj.homEquiv₂
  have hnat : ∀ {x : A} {f g f' : x ⟶ y} (χ : f ⟶ g) (ψ : F.map g ⟶ F.map f'),
      Θ f f' (F.map₂ χ ≫ ψ) = χ ≫ Θ g f' ψ := by
    intro x f g f' χ ψ
    change adj.homEquiv₂ ((n f).hom ≫ u x ◁ G.map₂ (F.map₂ χ ≫ ψ) ≫ (n f').inv) =
      χ ≫ adj.homEquiv₂ ((n g).hom ≫ u x ◁ G.map₂ ψ ≫ (n f').inv)
    rw [G.map₂_comp, Bicategory.whiskerLeft_comp, Category.assoc, ← reassoc_of% hn χ]
    simp only [Bicategory.Adjunction.homEquiv₂_apply, comp_whiskerRight]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    simp
  let ρ₀ := (Θ (u y ≫ r) (𝟙 y)).symm ((λ_ (u y)).inv ▷ r)
  let X₀ := (n (u y ≫ r)).hom ≫ u y ◁ G.map₂ ρ₀ ≫ (n (𝟙 y)).inv
  have hX₀ : adj.homEquiv₂ X₀ = (λ_ (u y)).inv ▷ r :=
    (Θ (u y ≫ r) (𝟙 y)).apply_symm_apply _
  refine ⟨Θ (𝟙 y) (𝟙 y) (𝟙 _) ≫ (λ_ (u y)).hom ▷ r, ρ₀, (Θ _ _).injective ?_, ?_⟩
  · rw [hnat, Equiv.apply_symm_apply, Category.assoc, hom_inv_whiskerRight, Category.comp_id]
  intro x f f'
  have key : Θ (f' ≫ u y ≫ r) f' (((F.mapComp f' (u y ≫ r)).hom ≫ F.map f' ◁ ρ₀ ≫
      (F.mapComp f' (𝟙 y)).inv) ≫ F.map₂ (ρ_ f').hom) = (α_ f' (u y) r).inv := by
    change adj.homEquiv₂ ((n (f' ≫ u y ≫ r)).hom ≫ u x ◁ G.map₂ (((F.mapComp f' (u y ≫ r)).hom ≫
      F.map f' ◁ ρ₀ ≫ (F.mapComp f' (𝟙 y)).inv) ≫ F.map₂ (ρ_ f').hom) ≫ (n f').inv) = _
    have e₂ : adj.homEquiv₂ (X₀ ≫ (λ_ (u y)).hom) = 𝟙 (u y ≫ r) := by
      have h : adj.homEquiv₂ X₀ ≫ (λ_ (u y)).hom ▷ r = 𝟙 (u y ≫ r) := by
        rw [hX₀, inv_hom_whiskerRight]
      simp only [Bicategory.Adjunction.homEquiv₂_apply, comp_whiskerRight, Category.assoc] at h ⊢
      exact h
    rw [G.map₂_comp, Bicategory.whiskerLeft_comp, Category.assoc, reassoc_of% hw f' ρ₀,
      ← reassoc_of% hn (ρ_ f').hom, Iso.hom_inv_id, Category.comp_id]
    refine Eq.trans (congrArg adj.homEquiv₂ ?_) ((homEquiv₂_whiskerLeft adj f'
      (X₀ ≫ (λ_ (u y)).hom)).trans ?_)
    · simp [X₀]
    · simp [e₂]
  have h : (fun φ : f ⟶ f' ≫ u y ≫ r => F.map₂ φ ≫ ((F.mapComp f' (u y ≫ r)).hom ≫
      F.map f' ◁ ρ₀ ≫ (F.mapComp f' (𝟙 y)).inv) ≫ F.map₂ (ρ_ f').hom) =
      ((Iso.homCongr (Iso.refl f) (α_ f' (u y) r).symm).trans (Θ f f').symm) :=
    funext fun φ => (Θ f f').injective (by
      rw [hnat, key]
      simp)
  exact h ▸ Equiv.bijective _

/-- **Points of a left biadjoint**: at every object there is an endomorphism `S` with a point of
its image, such that a 2-morphism between images is a 2-morphism into `f' ≫ S` followed by the
point, once each. -/
theorem exists_points
    (zig : ∀ a, IsEquivalence (F.map (η.app a) ≫ ε.app (F.obj a)))
    (zag : ∀ b, IsEquivalence (η.app (G.obj b) ≫ G.map (ε.app b))) {y : A}
    {r : G.obj (F.obj y) ⟶ y}
    (adj : Bicategory.Adjunction (η.app y : y ⟶ G.obj (F.obj y)) r) :
    let S : y ⟶ y := (η.app y : y ⟶ G.obj (F.obj y)) ≫ r
    ∃ (ι : 𝟙 y ⟶ S) (ρ : F.map S ⟶ F.map (𝟙 y)), F.map₂ ι ≫ ρ = 𝟙 _ ∧
      ∀ {x : A} (f f' : x ⟶ y), Function.Bijective fun φ : f ⟶ f' ≫ S =>
        F.map₂ φ ≫ ((F.mapComp f' S).hom ≫ F.map f' ◁ ρ ≫ (F.mapComp f' (𝟙 y)).inv) ≫
          F.map₂ (ρ_ f').hom :=
  exists_points_of_natural (fun a => η.app a) (fun h => η.naturality h)
    (fun χ => η.naturality_naturality χ) (fun f _ _ ψ => unit_conj_whiskerLeft η f ψ)
    (fun x => isEquivalence_precompUnit η ε zig zag x (F.obj y)) adj

end FarTopology.Fusion
