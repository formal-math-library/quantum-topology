import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Extension
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Bases whose values span

The values of a functor `b : E ⥤ P` span if morphisms out of the image of an object of `P` under a
right exact linear functor are known on the images of the morphisms into it from values of `b`.
Extension bases span, equations between morphisms out of values of several such functors in several
variables are checked one variable after another, and a functor whose single value generates every
object by finite sums and has scalar endomorphisms only is a base for transformations.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.16.
-/

open CategoryTheory Limits

namespace Canon

universe w v u v₁ v₂ u₁ u₂

variable (k : Type w) [CommRing k] {E : Type u₁} [Category.{v₁} E] {P : Type u} [Category.{v} P]
  [Abelian P] [Linear k P]

/-- The values of a functor span: through every right exact linear functor, morphisms out of an
object are known on the morphisms into it from the values. -/
def IsSpanningBase (b : E ⥤ P) : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] [Linear k A] (G : P ⥤ A), IsRightExactLinear k G →
    ∀ {Z : P} {W : A} (f g : G.obj Z ⟶ W),
      (∀ (x : E) (a : b.obj x ⟶ Z), G.map a ≫ f = G.map a ≫ g) → f = g

variable {k} {b : E ⥤ P}

/-- Morphisms out of the image of an object under a right exact linear functor are known on the
values of a spanning base. -/
theorem IsSpanningBase.hom_ext (hb : IsSpanningBase k b) {A : Type u} [Category.{v} A] [Abelian A]
    [Linear k A] {G : P ⥤ A} (hG : IsRightExactLinear k G) {Z : P} {W : A} {f g : G.obj Z ⟶ W}
    (h : ∀ (x : E) (a : b.obj x ⟶ Z), G.map a ≫ f = G.map a ≫ g) : f = g :=
  hb A G hG f g h

/-- A functor reaching every object by an epimorphism from one of its values spans. -/
theorem isSpanningBase_of_epi (h : ∀ Z : P, ∃ (x : E) (π : b.obj x ⟶ Z), Epi π) :
    IsSpanningBase k b := fun A _ _ _ G hG Z W f g e ↦ by
  obtain ⟨_, _, _⟩ := hG
  obtain ⟨x, π, hπ⟩ := h Z
  exact (cancel_epi (G.map π)).1 (e x π)

/-- An extension base reaches every object by an epimorphism from one of its values. -/
theorem IsExtensionBase.exists_epi (hb : IsExtensionBase k b) (Z : P) :
    ∃ (x : E) (π : b.obj x ⟶ Z), Epi π := by
  obtain ⟨x, y, g, π, hw, ⟨hc⟩⟩ := hb.presentation Z
  exact ⟨y, π, Cofork.IsColimit.epi hc⟩

/-- An extension base spans. -/
theorem IsExtensionBase.isSpanningBase (hb : IsExtensionBase k b) : IsSpanningBase k b :=
  isSpanningBase_of_epi hb.exists_epi

/-- A transformation base reaching every object by an epimorphism from one of its values is an
extension base. -/
theorem IsTransformationBase.isExtensionBase_of_epi (hb : IsTransformationBase k b)
    (h : ∀ Z : P, ∃ (x : E) (π : b.obj x ⟶ Z), Epi π) : IsExtensionBase k b where
  toIsTransformationBase := hb
  presentation Z := by
    obtain ⟨y, π, hπ⟩ := h Z
    obtain ⟨x, q, hq⟩ := h (kernel π)
    refine ⟨x, y, q ≫ kernel.ι π, π, by rw [Category.assoc, kernel.condition, comp_zero], ⟨?_⟩⟩
    exact isCokernelEpiComp (Abelian.epiIsCokernelOfKernel
      (KernelFork.ofι (kernel.ι π) (kernel.condition π)) (kernelIsKernel π)) q rfl

/-- Morphisms out of a value of a bifunctor are known on the values of two spanning bases. -/
theorem IsSpanningBase.hom_ext₂ (hb : IsSpanningBase k b) {E' : Type u₂} [Category.{v₂} E']
    {P' : Type u} [Category.{v} P'] [Abelian P'] [Linear k P'] {b' : E' ⥤ P'}
    (hb' : IsSpanningBase k b') {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {T : P ⥤ P' ⥤ A} (hT : ∀ Z, IsRightExactLinear k (T.obj Z))
    (hT' : ∀ Z', IsRightExactLinear k (T.flip.obj Z')) {Z : P} {Z' : P'} {W : A}
    {f g : (T.obj Z).obj Z' ⟶ W}
    (h : ∀ (x : E) (a : b.obj x ⟶ Z) (y : E') (a' : b'.obj y ⟶ Z'),
      (T.map a).app (b'.obj y) ≫ (T.obj Z).map a' ≫ f =
        (T.map a).app (b'.obj y) ≫ (T.obj Z).map a' ≫ g) : f = g :=
  hb'.hom_ext (hT Z) fun y a' ↦ hb.hom_ext (hT' (b'.obj y)) fun x a ↦ h x a y a'

section Generated

variable {c : P} (hgen : ∀ X : P, ∃ (n : ℕ) (ι : Fin n → (c ⟶ X)) (π : Fin n → (X ⟶ c)),
  ∑ s, π s ≫ ι s = 𝟙 X)
include hgen

/-- A constant functor at an object generating all objects by finite sums spans. -/
theorem isSpanningBase_const [Nonempty E] : IsSpanningBase k ((Functor.const E).obj c) :=
  fun A _ _ _ G hG Z W f g e ↦ by
    obtain ⟨_, _, _⟩ := hG
    obtain ⟨n, ι, π, hs⟩ := hgen Z
    have key : ∀ t : G.obj Z ⟶ W, t = ∑ s, G.map (π s) ≫ G.map (ι s) ≫ t := fun t ↦ by
      simp only [← Functor.map_comp_assoc, ← Preadditive.sum_comp, ← Functor.map_sum, hs,
        CategoryTheory.Functor.map_id, Category.id_comp]
    rw [key f, key g]
    exact Finset.sum_congr rfl fun s _ ↦
      congrArg (G.map (π s) ≫ ·) (e (Classical.arbitrary E) (ι s))

/-- A constant functor at an object which generates all objects by finite sums and has scalar
endomorphisms only is a base for transformations. -/
theorem isTransformationBase_const [Nonempty E] [Subsingleton E]
    (hend : ∀ e : c ⟶ c, ∃ r : k, r • 𝟙 c = e) :
    IsTransformationBase k ((Functor.const E).obj c) where
  bijective A _ _ _ G G' hG hG' := by
    obtain ⟨_, _, _⟩ := hG
    obtain ⟨_, _, _⟩ := hG'
    have ext : ∀ {X : P} {W : A} (f g : G.obj X ⟶ W),
        (∀ a : c ⟶ X, G.map a ≫ f = G.map a ≫ g) → f = g := fun {X W} f g e ↦
      (isSpanningBase_const (k := k) (E := E) hgen).hom_ext
        ⟨inferInstance, inferInstance, inferInstance⟩ fun _ a ↦ e a
    let x₀ : E := Classical.arbitrary E
    refine ⟨fun η θ h ↦ NatTrans.ext (funext fun X ↦ ext _ _ fun a ↦ ?_), fun θ ↦ ?_⟩
    · have h₀ : η.app c = θ.app c := congr_app h x₀
      rw [η.naturality, θ.naturality, h₀]
    choose n ι π hs using hgen
    let t : G.obj c ⟶ G'.obj c := θ.app x₀
    have ht : ∀ e : c ⟶ c, G.map e ≫ t = t ≫ G'.map e := fun e ↦ by
      obtain ⟨r, rfl⟩ := hend e
      simp [Functor.map_smul]
    let ψ : ∀ X, G.obj X ⟶ G'.obj X := fun X ↦ ∑ s, G.map (π X s) ≫ t ≫ G'.map (ι X s)
    have hψ : ∀ {X : P} (a : c ⟶ X), G.map a ≫ ψ X = t ≫ G'.map a := fun {X} a ↦ by
      simp only [ψ, Preadditive.comp_sum, ← Functor.map_comp_assoc]
      simp only [reassoc_of% (ht _), ← Functor.map_comp, ← Preadditive.comp_sum, ← Functor.map_sum,
        Category.assoc, hs, Category.comp_id]
    refine ⟨{ app := ψ, naturality := fun X Y f ↦ ext _ _ fun a ↦ ?_ },
      NatTrans.ext (funext fun x ↦ ?_)⟩
    · rw [← Functor.map_comp_assoc, hψ, reassoc_of% (hψ a), ← Functor.map_comp]
    · rw [Subsingleton.elim x x₀]
      change ψ c = t
      have h := hψ (𝟙 c)
      rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id] at h

end Generated

end Canon
